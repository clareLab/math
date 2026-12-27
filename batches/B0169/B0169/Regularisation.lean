module

public import B0169.BilinearRestriction
public import B0169.BilinearSlope

@[expose] public section

namespace B0169

open Module LinearMap

variable {E : Type*} [Field E]

def bilinComp {U W : Type*} [AddCommGroup U] [Module E U] [AddCommGroup W] [Module E W]
    (f : U →ₗ[E] W) : (W →ₗ[E] W →ₗ[E] E) →ₗ[E] (U →ₗ[E] U →ₗ[E] E) where
  toFun β := β.compl₁₂ f f
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp

theorem bilinComp_apply {U W : Type*} [AddCommGroup U] [Module E U] [AddCommGroup W]
    [Module E W] (f : U →ₗ[E] W) (β : W →ₗ[E] W →ₗ[E] E) (x y : U) :
    bilinComp f β x y = β (f x) (f y) := rfl

theorem bilinComp_comp {U U' W : Type*} [AddCommGroup U] [Module E U] [AddCommGroup U']
    [Module E U'] [AddCommGroup W] [Module E W] (f : U →ₗ[E] U') (g : U' →ₗ[E] W) :
    bilinComp (g ∘ₗ f) = bilinComp f ∘ₗ bilinComp (E := E) g :=
  LinearMap.ext fun _ => LinearMap.ext₂ fun _ _ => rfl

def IsFlipStable {W : Type*} [AddCommGroup W] [Module E W]
    (B : Submodule E (W →ₗ[E] W →ₗ[E] E)) : Prop :=
  ∀ β ∈ B, β.flip ∈ B

theorem IsFlipStable.map_bilinComp {U W : Type*} [AddCommGroup U] [Module E U] [AddCommGroup W]
    [Module E W] {B : Submodule E (W →ₗ[E] W →ₗ[E] E)} (hB : IsFlipStable B) (f : U →ₗ[E] W) :
    IsFlipStable (B.map (bilinComp f)) := by
  rintro _ ⟨β, hβ, rfl⟩
  exact ⟨β.flip, hB β hβ, LinearMap.ext₂ fun _ _ => rfl⟩

theorem finrank_map_add_finrank_le {M N : Type*} [AddCommMonoid M] [Module E M]
    [Module.Finite E M] [AddCommMonoid N] [Module E N] (φ : M →ₗ[E] N)
    {B D : Submodule E M} (hDB : D ≤ B) (hD : D ≤ ker φ) :
    finrank E (B.map φ) + finrank E D ≤ finrank E B := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup E
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup E
  let _ : AddCommGroup B := Module.addCommMonoidToAddCommGroup E
  let _ : AddCommGroup D := Module.addCommMonoidToAddCommGroup E
  have : Module.Finite E B := Module.Finite.of_injective B.subtype Subtype.val_injective
  have h1 := (φ.domRestrict B).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : D.comap B.subtype ≤ ker (φ.domRestrict B) := by
    intro x hx
    rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
    exact LinearMap.mem_ker.1 (hD hx)
  let _ : AddCommGroup ↥(ker (φ.domRestrict B)) := Module.addCommMonoidToAddCommGroup E
  have h3 := Submodule.finrank_mono h2
  rw [(Submodule.comapSubtypeEquivOfLe hDB).finrank_eq] at h3
  omega

theorem eq_bot_of_finrank_eq_zero {M : Type*} [AddCommMonoid M] [Module E M] [Module.Finite E M]
    (D : Submodule E M) (h : finrank E D = 0) : D = ⊥ := by
  let _ : AddCommGroup M := Module.addCommMonoidToAddCommGroup E
  let _ : AddCommGroup D := Module.addCommMonoidToAddCommGroup E
  have : Module.Finite E D := Module.Finite.of_injective D.subtype Subtype.val_injective
  exact Submodule.finrank_eq_zero.1 h

variable [Fintype E] {E₃ : Type*} [Field E₃] [Fintype E₃] [Algebra E E₃]
  {W : Type} [AddCommGroup W] [Module E W] [FiniteDimensional E W]

theorem exists_hasSlopeGT_le (hE₃ : finrank E E₃ = 3) (B₀ : Submodule E (W →ₗ[E] W →ₗ[E] E))
    (L : ℕ) : ∀ n : ℕ, ∀ U : Submodule E W, finrank E (B₀.map (bilinComp U.subtype)) ≤ n →
      ∃ U' : Submodule E W, U' ≤ U ∧
        finrank E U ≤ finrank E U' + 8 * L * finrank E (B₀.map (bilinComp U.subtype)) ∧
        HasSlopeGT (B₀.map (bilinComp U'.subtype)) L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU
  by_cases h : HasSlopeGT (B₀.map (bilinComp U.subtype)) L
  · exact ⟨U, le_rfl, by omega, h⟩
  simp only [HasSlopeGT] at h
  push Not at h
  obtain ⟨D, hDB, hD0, hD⟩ := h
  obtain ⟨X', Y', h1, h2, h0⟩ :=
    exists_vanishing_restriction_submodule hE₃ D (L * finrank E D) hD
  set Z : Submodule E U := X' ⊓ Y'
  have hZ : finrank E U + finrank E U ≤ finrank E Z + finrank E U + 8 * (L * finrank E D) := by
    have e : finrank E ↥(X' ⊔ Y') + finrank E Z = finrank E X' + finrank E Y' :=
      Submodule.finrank_sup_add_finrank_inf_eq X' Y'
    have f := Submodule.finrank_le (X' ⊔ Y')
    omega
  set U₁ : Submodule E W := Z.map U.subtype
  have hU₁ : U₁ ≤ U := Submodule.map_subtype_le U Z
  have hrank : finrank E Z = finrank E U₁ :=
    (Submodule.equivMapOfInjective U.subtype Subtype.val_injective Z).finrank_eq
  set ι := Submodule.inclusion hU₁
  have hsub : U.subtype ∘ₗ ι = U₁.subtype := Submodule.subtype_comp_inclusion U₁ U hU₁
  have hmap : B₀.map (bilinComp U₁.subtype) = (B₀.map (bilinComp U.subtype)).map (bilinComp ι) := by
    rw [← hsub, bilinComp_comp, Submodule.map_comp]
  have hker : D ≤ ker (bilinComp ι) := by
    intro β hβ
    rw [LinearMap.mem_ker]
    refine LinearMap.ext₂ fun x y => ?_
    have hmemZ : ∀ x : U₁, ι x ∈ Z := by
      intro x
      obtain ⟨z, hz, e⟩ := x.2
      have hx : ι x = z := Subtype.ext ((Submodule.coe_inclusion hU₁ x).trans e.symm)
      rw [hx]
      exact hz
    rw [bilinComp_apply]
    exact h0 β hβ (ι x) (Submodule.mem_inf.1 (hmemZ x)).1 (ι y) (Submodule.mem_inf.1 (hmemZ y)).2
  have : Module.Finite E (↥U →ₗ[E] ↥U →ₗ[E] E) := Module.Finite.linearMap E E _ _
  have hdim := finrank_map_add_finrank_le (bilinComp ι) hDB hker
  rw [← hmap] at hdim
  have hpos : 0 < finrank E D := Nat.pos_of_ne_zero fun h => hD0 (eq_bot_of_finrank_eq_zero D h)
  obtain ⟨U', hU'U₁, hc, hs⟩ :=
    ih (finrank E (B₀.map (bilinComp U₁.subtype))) (by omega) U₁ le_rfl
  refine ⟨U', hU'U₁.trans hU₁, ?_, hs⟩
  have hm := Nat.mul_le_mul_left (8 * L) hdim
  rw [mul_add] at hm
  have e : 8 * (L * finrank E D) = 8 * L * finrank E D := by ring
  rw [e] at hZ
  linarith

theorem exists_hasSlopeGT (hE₃ : finrank E E₃ = 3) (B₀ : Submodule E (W →ₗ[E] W →ₗ[E] E))
    (L : ℕ) : ∃ U : Submodule E W, finrank E W ≤ finrank E U + 8 * L * finrank E B₀ ∧
      HasSlopeGT (B₀.map (bilinComp U.subtype)) L := by
  obtain ⟨U, -, hc, hs⟩ := exists_hasSlopeGT_le hE₃ B₀ L _ ⊤ le_rfl
  refine ⟨U, ?_, hs⟩
  have h1 := Submodule.finrank_map_le (bilinComp (⊤ : Submodule E W).subtype) B₀
  have h2 := Nat.mul_le_mul_left (8 * L) h1
  rw [finrank_top] at hc
  linarith

end B0169

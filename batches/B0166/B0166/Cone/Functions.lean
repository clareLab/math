module

public import B0166.Cone.PowerMaps
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace B0166

open MvPolynomial Finset Module

variable {F E B : Type*} [Field F] [AddCommGroup E] [Module F E] [AddCommGroup B] [Module F B]

variable (F E) in
def homogeneousFunctions (d : ℕ) : Submodule F (E → F) :=
  Submodule.span F (Set.range fun ℓ : Fin d → Module.Dual F E => fun x => ∏ i, ℓ i x)

theorem prod_mem_homogeneousFunctions {d : ℕ} (ℓ : Fin d → Module.Dual F E) :
    (fun x => ∏ i, ℓ i x) ∈ homogeneousFunctions F E d :=
  Submodule.subset_span ⟨ℓ, rfl⟩

theorem dual_mem_homogeneousFunctions (ℓ : Module.Dual F E) :
    (fun x => ℓ x) ∈ homogeneousFunctions F E 1 := by
  have := prod_mem_homogeneousFunctions (fun _ : Fin 1 => ℓ)
  simpa using this

theorem comp_mem_homogeneousFunctions {E' : Type*} [AddCommGroup E'] [Module F E'] {d : ℕ}
    {φ : E → F} (hφ : φ ∈ homogeneousFunctions F E d) (L : E' →ₗ[F] E) :
    (fun x => φ (L x)) ∈ homogeneousFunctions F E' d := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨ℓ, rfl⟩ := hφ
    exact prod_mem_homogeneousFunctions (fun i => (ℓ i).comp L)
  | zero => exact Submodule.zero_mem _
  | add φ ψ _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | smul c φ _ h => exact Submodule.smul_mem _ c h

theorem homogeneousFunctions_smul {d : ℕ} {φ : E → F} (hφ : φ ∈ homogeneousFunctions F E d)
    (c : F) (x : E) : φ (c • x) = c ^ d * φ x := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨ℓ, rfl⟩ := hφ
    simp [prod_mul_distrib]
  | zero => simp
  | add φ ψ _ _ h1 h2 => simp [h1, h2, mul_add]
  | smul a φ _ h => simp only [Pi.smul_apply, smul_eq_mul, h]; ring

theorem exists_polynomial_of_mem {m : ℕ} (b : Basis (Fin m) F E) {d : ℕ} {φ : E → F}
    (hφ : φ ∈ homogeneousFunctions F E d) :
    ∃ p : MvPolynomial (Fin m) F, p.IsHomogeneous d ∧ ∀ x, φ x = eval (b.equivFun x) p := by
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨ℓ, rfl⟩ := hφ
    refine ⟨∏ i, ∑ j, C (ℓ i (b j)) * X j, ?_, fun x => ?_⟩
    · have h := IsHomogeneous.prod (univ : Finset (Fin d)) (fun i => ∑ j, C (ℓ i (b j)) * X j)
        (fun _ => 1) (fun i _ => IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X F j).C_mul _)
      simpa using h
    · simp only [map_prod, map_sum, map_mul, eval_C, eval_X]
      refine prod_congr rfl fun i _ => ?_
      conv_lhs => rw [← b.sum_equivFun x]
      rw [map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  | zero => exact ⟨0, isHomogeneous_zero (Fin m) F d, fun x => by simp⟩
  | add φ ψ _ _ h1 h2 =>
    obtain ⟨p, hp, hpx⟩ := h1
    obtain ⟨q, hq, hqx⟩ := h2
    exact ⟨p + q, hp.add hq, fun x => by simp [hpx, hqx]⟩
  | smul c φ _ h =>
    obtain ⟨p, hp, hpx⟩ := h
    exact ⟨C c * p, hp.C_mul c, fun x => by simp [hpx]⟩

theorem power_mem_homogeneousFunctions [FiniteDimensional F E] (μ : BilinearProduct F E)
    (ℓ : Module.Dual F E) (m : ℕ) :
    (fun x => ℓ (power μ (m + 1) x)) ∈ homogeneousFunctions F E (m + 1) := by
  let b := Module.finBasis F E
  have e : (fun x => ℓ (power μ (m + 1) x)) = ∑ w : Fin (m + 1) → Fin (finrank F E),
      ℓ (wordProductOf μ (fun k => b k) w) • fun x => ∏ j, (b.coord (w j)) x := by
    funext x
    conv_lhs => rw [← b.sum_equivFun x]
    rw [power_sum_expansion, map_sum]
    simp [Finset.sum_apply, map_smul, Basis.equivFun_apply, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (prod_mem_homogeneousFunctions _)

variable (F) in
def IsHomogeneousMap (G : E → B) (d : ℕ) : Prop :=
  ∀ ℓ : Module.Dual F B, (fun x => ℓ (G x)) ∈ homogeneousFunctions F E d

theorem isHomogeneousMap_power [FiniteDimensional F E] (μ : BilinearProduct F E) {n : ℕ}
    (hn : 1 ≤ n) : IsHomogeneousMap F (power μ n) n := by
  intro ℓ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact power_mem_homogeneousFunctions μ ℓ m

theorem isHomogeneousMap_linear (L : E →ₗ[F] B) : IsHomogeneousMap F L 1 := fun ℓ =>
  dual_mem_homogeneousFunctions (ℓ.comp L)

theorem isHomogeneousMap_zero (d : ℕ) : IsHomogeneousMap F (fun _ : E => (0 : B)) d := by
  intro ℓ
  simp only [map_zero]
  exact (homogeneousFunctions F E d).zero_mem

theorem IsHomogeneousMap.comp_linear {E' : Type*} [AddCommGroup E'] [Module F E'] {G : E → B}
    {d : ℕ} (hG : IsHomogeneousMap F G d) (L : E' →ₗ[F] E) :
    IsHomogeneousMap F (fun x => G (L x)) d := fun ℓ => comp_mem_homogeneousFunctions (hG ℓ) L

theorem IsHomogeneousMap.linear_comp {B' : Type*} [AddCommGroup B'] [Module F B'] {G : E → B}
    {d : ℕ} (hG : IsHomogeneousMap F G d) (L : B →ₗ[F] B') :
    IsHomogeneousMap F (fun x => L (G x)) d := fun ℓ => hG (ℓ.comp L)

theorem IsHomogeneousMap.add {G G' : E → B} {d : ℕ} (hG : IsHomogeneousMap F G d)
    (hG' : IsHomogeneousMap F G' d) : IsHomogeneousMap F (fun x => G x + G' x) d := by
  intro ℓ
  simp only [map_add]
  exact Submodule.add_mem _ (hG ℓ) (hG' ℓ)

theorem IsHomogeneousMap.apply_smul {G : E → B} {d : ℕ} (hG : IsHomogeneousMap F G d) (c : F)
    (x : E) : G (c • x) = c ^ d • G x := by
  rw [← sub_eq_zero, ← forall_dual_apply_eq_zero_iff F]
  intro ℓ
  rw [map_sub, map_smul, homogeneousFunctions_smul (hG ℓ), smul_eq_mul, sub_self]

variable (F) in
def IsCone (X : Set E) : Prop :=
  ∃ (s : ℕ) (φ : Fin s → E → F) (d : Fin s → ℕ), (∀ i, φ i ∈ homogeneousFunctions F E (d i)) ∧
    ∀ x, x ∈ X ↔ ∀ i, φ i x = 0

theorem IsCone.smul_mem {X : Set E} (hX : IsCone F X) {x : E} (hx : x ∈ X) (c : F) :
    c • x ∈ X := by
  obtain ⟨s, φ, d, hφ, hX⟩ := hX
  rw [hX] at hx ⊢
  intro i
  rw [homogeneousFunctions_smul (hφ i), hx i, mul_zero]

theorem isCone_preimage [FiniteDimensional F B] {G : E → B} {d : ℕ}
    (hG : IsHomogeneousMap F G d) (W : Submodule F B) : IsCone F {x | G x ∈ W} := by
  let π : B →ₗ[F] (Fin (finrank F (B ⧸ W)) → F) :=
    (Module.finBasis F (B ⧸ W)).equivFun.toLinearMap ∘ₗ W.mkQ
  refine ⟨_, fun i x => π (G x) i, fun _ => d, fun i => hG ((LinearMap.proj i).comp π), ?_⟩
  intro x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h i
    simp [π, (Submodule.Quotient.mk_eq_zero W).mpr h]
  · intro h
    have h0 : π (G x) = 0 := funext h
    simp only [π, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact h0

theorem IsCone.prod {E' : Type*} [AddCommGroup E'] [Module F E'] {X : Set E} {Y : Set E'}
    (hX : IsCone F X) (hY : IsCone F Y) : IsCone F (X ×ˢ Y) := by
  obtain ⟨s, φ, d, hφ, hX⟩ := hX
  obtain ⟨s', φ', d', hφ', hY⟩ := hY
  refine ⟨s + s', Fin.append (fun i x => φ i x.1) (fun i x => φ' i x.2), Fin.append d d',
    fun i => ?_, fun x => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using comp_mem_homogeneousFunctions (hφ i) (LinearMap.fst F E E')
    · simpa using comp_mem_homogeneousFunctions (hφ' i) (LinearMap.snd F E E')
  · rw [Set.mem_prod, hX, hY]
    constructor
    · rintro ⟨h1, h2⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using h1 i
      · simpa using h2 i
    · intro h
      exact ⟨fun i => by simpa using h (Fin.castAdd s' i),
        fun i => by simpa using h (Fin.natAdd s i)⟩

end B0166

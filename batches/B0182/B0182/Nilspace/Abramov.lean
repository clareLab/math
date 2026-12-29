module

public import B0182.ShiftSystem.Abramov
public import B0063.Subabelian.Main
public import B0063.Translation.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

namespace B0182

open MeasureTheory Finset B0058 B0058.Nilspace
open scoped BigOperators

noncomputable def rationalCircleInclusion : AddCircle (1 : ℚ) →+ UnitAddCircle :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom (by
    intro x hx
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    refine AddSubgroup.mem_comap.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, ?_⟩)
    change n • (1 : ℝ) = ((n • (1 : ℚ) : ℚ) : ℝ)
    simp [zsmul_eq_mul])

theorem rationalCircleInclusion_injective : Function.Injective rationalCircleInclusion := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using QuotientAddGroup.induction_on with
  | H q =>
    change ((q : ℝ) : UnitAddCircle) = 0 at ha
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 ha
    change ((q : ℚ) : AddCircle (1 : ℚ)) = 0
    refine (AddCircle.coe_eq_zero_iff (p := (1 : ℚ))).2 ⟨n, ?_⟩
    simp only [zsmul_eq_mul, mul_one] at hn ⊢
    exact_mod_cast hn

theorem exists_addMonoidHom_unitAddCircle_ne {A : Type*} [AddCommGroup A] {a b : A}
    (h : a ≠ b) : ∃ χ : A →+ UnitAddCircle, χ a ≠ χ b := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (sub_ne_zero.2 h)
  refine ⟨rationalCircleInclusion.comp (c : A →+ AddCircle (1 : ℚ)), fun he => hc ?_⟩
  have e : (c : A →+ AddCircle (1 : ℚ)) (a - b) = 0 := by
    apply rationalCircleInclusion_injective
    rw [map_sub, map_sub, map_zero]
    exact sub_eq_zero.2 he
  exact e

theorem sum_neg_one_pow_smul_eq_zero {A : Type*} [AddCommGroup A] {k : ℕ}
    {c : (Fin (k + 1) → Fin 2) → A} (hc : c ∈ (CubeStructure.degree k A).cube (k + 1)) :
    ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • c (indicatorVertex S) = 0 := by
  have h := mobius_univ_eq_zero (mem_degree_iff.1 hc) (by simp)
  unfold mobius at h
  rwa [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h

theorem sum_neg_one_pow_smul_map_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {k : ℕ} {c : (Fin (k + 1) → Fin 2) → A} (hc : c ∈ (CubeStructure.degree k A).cube (k + 1))
    (χ : A →+ B) :
    ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • χ (c (indicatorVertex S)) = 0 := by
  refine (Finset.sum_congr rfl fun S _ => (map_zsmul χ _ _).symm).trans ?_
  rw [← map_sum, sum_neg_one_pow_smul_eq_zero hc, map_zero]

theorem sum_ite_indicatorVertex {Γ : Type*} [AddCommMonoid Γ] {n : ℕ} (γ : Fin n → Γ)
    (S : Finset (Fin n)) :
    (∑ i, if indicatorVertex S i = 1 then γ i else 0) = ∑ i ∈ S, γ i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  by_cases hi : i ∈ S <;> simp [indicatorVertex, hi]

section Cube

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X]

theorem const_mem_cube (N : Nilspace X) (n : ℕ) (x : X) :
    (fun _ : Fin n → Fin 2 => x) ∈ N.cube n :=
  N.comp_mem (fun _ : Fin n → Fin 2 => fun _ : Fin 1 => (0 : Fin 2))
    (IsDiscreteCubeMorphism.const _) _ (N.ergodic fun _ => x)

theorem vadd_sum_mem_cube {N : Nilspace X}
    (htrans : ∀ γ : Γ, B0063.Nilspace.IsTranslationOfHeight N 1 (γ +ᵥ ·)) {n : ℕ}
    (γ : Fin n → Γ) (x : X) :
    (fun v : Fin n → Fin 2 => (∑ i, if v i = 1 then γ i else 0) +ᵥ x) ∈ N.cube n := by
  classical
  suffices h : ∀ T : Finset (Fin n),
      (fun v : Fin n → Fin 2 => (∑ i ∈ T, if v i = 1 then γ i else 0) +ᵥ x) ∈ N.cube n from
    h univ
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using const_mem_cube N n x
  | insert a T ha ih =>
    have h := (htrans (γ a)).ite_mem (mem_cubeOn_fin.2 ih) (S := {a}) (by simp)
    refine mem_cubeOn_fin.1 ?_
    convert h using 1
    funext v
    rw [Finset.sum_insert ha]
    by_cases hv : v a = 1
    · simp [hv, add_vadd]
    · simp [hv]

end Cube

section Abramov

variable (Γ Z : Type*) [AddCommGroup Γ] [AddAction Γ Z] [TopologicalSpace Z]

def continuousPolynomialMaps (k : ℕ) : AddSubgroup C(Z, UnitAddCircle) where
  carrier := {P | ∀ (γ : Fin (k + 1) → Γ) (x : Z),
    ∑ S : Finset (Fin (k + 1)), ((-1 : ℤ) ^ (k + 1 - S.card)) • P ((∑ i ∈ S, γ i) +ᵥ x) = 0}
  add_mem' := fun {P Q} hP hQ γ x => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply, smul_add, sum_add_distrib] at *
    rw [hP γ x, hQ γ x, add_zero]
  zero_mem' := fun γ x => by simp
  neg_mem' := fun {P} hP γ x => by
    simp only [Set.mem_ofPred_eq, ContinuousMap.neg_apply, smul_neg, sum_neg_distrib] at *
    rw [hP γ x, neg_zero]

variable {Γ Z}

theorem mem_continuousPolynomialMaps {k : ℕ} {N : Nilspace Z}
    (hcube : ∀ (γ : Fin (k + 1) → Γ) (x : Z),
      (fun v : Fin (k + 1) → Fin 2 => (∑ i, if v i = 1 then γ i else 0) +ᵥ x) ∈ N.cube (k + 1))
    {A : Type*} [AddCommGroup A] {f : Z → A}
    (hf : N.toCubeStructure.IsMorphism (CubeStructure.degree k A) f) (χ : A →+ UnitAddCircle)
    (hc : Continuous fun x => χ (f x)) :
    (⟨fun x => χ (f x), hc⟩ : C(Z, UnitAddCircle)) ∈ continuousPolynomialMaps Γ Z k := by
  intro γ x
  rw [← sum_neg_one_pow_smul_map_eq_zero (hf _ _ (hcube γ x)) χ]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [ContinuousMap.coe_mk, Function.comp_apply, sum_ite_indicatorVertex]

variable [CompactSpace Z] [T2Space Z] [MeasurableSpace Z] [BorelSpace Z]

theorem isAbramov_of_separates {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≤ p + 2)
    (N : Nilspace Z)
    (hcube : ∀ (γ : Fin (k + 1) → Γ) (x : Z),
      (fun v : Fin (k + 1) → Fin 2 => (∑ i, if v i = 1 then γ i else 0) +ᵥ x) ∈ N.cube (k + 1))
    (hsep : ∀ x y : Z, x ≠ y → ∃ (Y : Type) (M : Nilspace Y) (ψ : Z → Y), Finite Y ∧
      IsLocallyConstant ψ ∧ M.IsStep k ∧ M.IsHomogeneous p ∧
      N.toCubeStructure.IsMorphism M.toCubeStructure ψ ∧ ψ x ≠ ψ y)
    (μ : Measure Z) [IsProbabilityMeasure μ] [μ.WeaklyRegular] :
    Statements.IsAbramov Γ μ k := by
  have hL : ∀ x y : Z, x ≠ y → ∃ P ∈ continuousPolynomialMaps Γ Z k, P x ≠ P y := by
    intro x y hxy
    obtain ⟨Y, M, ψ, hY, hψ, hstep, hhom, hmor, hne⟩ := hsep x y hxy
    have : Finite Y := hY
    obtain ⟨A, _, f, hf, hfm⟩ :=
      B0063.subabelianHomogeneousNilspaces p hp k hk Y M hstep hhom
    obtain ⟨χ, hχ⟩ := exists_addMonoidHom_unitAddCircle_ne (hf.ne hne)
    have hc : Continuous fun z => χ (f (ψ z)) := (hψ.comp fun y => χ (f y)).continuous
    exact ⟨_, mem_continuousPolynomialMaps hcube (f := fun z => f (ψ z))
      (fun n c hc => hfm n _ (hmor n c hc)) χ hc, hχ⟩
  intro f hf ε hε
  obtain ⟨n, c, P, hP, h⟩ := exists_eLpNorm_sub_sum_lt (continuousPolynomialMaps Γ Z k) μ hL hf hε
  exact ⟨n, c, fun i => P i, fun i => ⟨(P i).continuous.measurable, fun γ =>
    ae_of_all _ fun x => hP i γ x⟩, h⟩

theorem isAbramov_of_isTranslationOfHeight {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : k ≤ p + 2)
    (N : Nilspace Z) (htrans : ∀ γ : Γ, B0063.Nilspace.IsTranslationOfHeight N 1 (γ +ᵥ ·))
    (hsep : ∀ x y : Z, x ≠ y → ∃ (Y : Type) (M : Nilspace Y) (ψ : Z → Y), Finite Y ∧
      IsLocallyConstant ψ ∧ M.IsStep k ∧ M.IsHomogeneous p ∧
      N.toCubeStructure.IsMorphism M.toCubeStructure ψ ∧ ψ x ≠ ψ y)
    (μ : Measure Z) [IsProbabilityMeasure μ] [μ.WeaklyRegular] :
    Statements.IsAbramov Γ μ k :=
  isAbramov_of_separates hp hk N (fun γ x => vadd_sum_mem_cube htrans γ x) hsep μ

end Abramov

end B0182

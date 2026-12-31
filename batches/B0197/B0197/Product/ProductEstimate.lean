module

public import B0197.Product.ProductLift
public import B0197.Product.FactorBounds
public import B0197.Kernel.EnergyComparison
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem sum_prod_partial_sub {m : ℕ} (J : Finset ℤ) (u : Fin (m + 1) → ℤ → ℝ) :
    ∑ j ∈ J, (∏ t, ∑ i ∈ J with i ≤ j, u t i - ∏ t, ∑ i ∈ J with i ≤ j - 1, u t i) =
      ∏ t, ∑ i ∈ J, u t i := by
  classical
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert a J hlt ih =>
    have ha : a ∉ J := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha]
    have h1 : ∀ j ∈ J, ∀ t, ∑ i ∈ insert a J with i ≤ j, u t i =
        ∑ i ∈ J with i ≤ j, u t i := fun j hj t => by
      rw [Finset.filter_insert, ite_eq_right (not_le.2 (hlt j hj))]
    have h2 : ∀ j ∈ J, ∀ t, ∑ i ∈ insert a J with i ≤ j - 1, u t i =
        ∑ i ∈ J with i ≤ j - 1, u t i := fun j hj t => by
      have := hlt j hj
      rw [Finset.filter_insert, ite_eq_right (by omega)]
    have h3 : ∀ t, ∑ i ∈ insert a J with i ≤ a, u t i = ∑ i ∈ insert a J, u t i := fun t => by
      rw [Finset.filter_true_of_mem fun i hi => ?_]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact le_rfl
      · exact (hlt i hi).le
    have h4 : ∀ t, ∑ i ∈ insert a J with i ≤ a - 1, u t i = ∑ i ∈ J, u t i := fun t => by
      rw [Finset.filter_insert, ite_eq_right (by omega),
        Finset.filter_true_of_mem fun i hi => by have := hlt i hi; omega]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [Finset.prod_congr rfl fun t _ => h1 j hj t, Finset.prod_congr rfl fun t _ => h2 j hj t],
      ih]
    simp only [h3, h4]
    ring

theorem prod_sub_prod_eq_sum {m : ℕ} (A B : Fin m → ℝ) :
    ∏ t, A t - ∏ t, B t =
      ∑ s, (A s - B s) * ∏ t, (if t < s then B t else if s < t then A t else 1) := by
  have h := Finset.prod_sub_ordered Finset.univ A (fun t => A t - B t)
  simp only [sub_sub_cancel] at h
  rw [h, sub_sub_cancel]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc]
  congr 1
  rw [Finset.prod_ite, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_filter]
  congr 1
  refine Finset.prod_congr (Finset.ext fun t => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨not_lt.2 h.le, h⟩, fun h => h.2⟩

theorem partialComponent_eq_sum (hk : 0 < k) {a : Test k} {J : Finset ℤ} (hJ : a.support ⊆ J)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (j : ℤ) (x : Heis k) :
    partialComponent a p j x = ∑ i ∈ J with i ≤ j, layerComponent i p (a i) x := by
  rw [partialComponent]
  refine Finset.sum_subset (fun i hi => ?_) (fun i hi hni => ?_)
  · rw [Finset.mem_filter] at hi ⊢
    exact ⟨hJ hi.1, hi.2⟩
  · rw [Finset.mem_filter] at hi hni
    have : a i = 0 := Finsupp.notMem_support_iff.1 fun h => hni ⟨h, hi.2⟩
    rw [this, layerComponent_zero hk]

theorem inner_gradientField_eq_sum_of_subset (hk : 0 < k) {a : Test k} {J : Finset ℤ}
    (hJ : a.support ⊆ J) (p : (Fin k → ℝ) × (Fin k → ℝ)) (x : Heis k) :
    inner ℝ (gradientField hk a x) (horizontalEquiv k p) =
      ∑ i ∈ J, layerComponent i p (a i) x := by
  rw [inner_gradientField_eq_sum]
  refine Finset.sum_subset hJ fun i _ hni => ?_
  rw [Finsupp.notMem_support_iff.1 hni, layerComponent_zero hk]

theorem partialComponent_sub (hk : 0 < k) (a : Test k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (j : ℤ) (x : Heis k) :
    partialComponent a p j x - partialComponent a p (j - 1) x = layerComponent j p (a j) x := by
  classical
  have hJ : a.support ⊆ insert j a.support := Finset.subset_insert _ _
  rw [partialComponent_eq_sum hk hJ, partialComponent_eq_sum hk hJ]
  have e : (insert j a.support).filter (fun i => i ≤ j) =
      insert j ((insert j a.support).filter (fun i => i ≤ j - 1)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hij : i = j
      · exact Or.inl hij
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨Or.inl rfl, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [e, Finset.sum_insert fun h => by have := (Finset.mem_filter.1 h).2; omega,
    add_sub_cancel_right]

theorem testNormSq_eq_sum (a : Test k) {J : Finset ℤ} (hJ : a.support ⊆ J) :
    testNormSq a = ∑ j ∈ J, ‖a j‖ ^ 2 := by
  rw [testNormSq, Finsupp.sum]
  refine Finset.sum_subset hJ fun i _ hni => ?_
  rw [Finsupp.notMem_support_iff.1 hni, norm_zero, sq, mul_zero]

theorem testNormSq_le_one (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k) : testNormSq a ≤ 1 := by
  obtain ⟨M, hM0, h1, -⟩ := (testBall_iff_gradient hk a).1 ha
  have h0 : 0 ≤ testNormSq a := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : √(testNormSq a) ≤ 1 := by linarith
  calc testNormSq a = √(testNormSq a) ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ 1 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = 1 := one_pow 2

theorem contDiff_coordRep_partialComponent (hk : 0 < k) (a : Test k)
    (p : (Fin k → ℝ) × (Fin k → ℝ)) (j : ℤ) : ContDiff ℝ ∞ (coordRep (partialComponent a p j)) :=
  ContDiff.sum fun i _ => contDiff_coordRep_layerComponent hk i p (a i)

def monomialFactor {m : ℕ} (b : Fin m → Test k) (p : Fin m → (Fin k → ℝ) × (Fin k → ℝ))
    (j : ℤ) (s t : Fin m) (x : Heis k) : ℝ :=
  if t < s then partialComponent (b t) (p t) (j - 1) x
  else if s < t then partialComponent (b t) (p t) j x else 1

theorem monomialFactor_eq {m : ℕ} (b : Fin m → Test k) (p : Fin m → (Fin k → ℝ) × (Fin k → ℝ))
    (j : ℤ) (s t : Fin m) :
    monomialFactor b p j s t = partialComponent (b t) (p t) (j - 1) ∨
      monomialFactor b p j s t = partialComponent (b t) (p t) j ∨
      monomialFactor b p j s t = fun _ => 1 := by
  by_cases h1 : t < s
  · exact Or.inl (funext fun x => by simp only [monomialFactor, ite_eq_left h1])
  · by_cases h2 : s < t
    · exact Or.inr (Or.inl (funext fun x => by
        simp only [monomialFactor, ite_eq_right h1, ite_eq_left h2]))
    · exact Or.inr (Or.inr (funext fun x => by
        simp only [monomialFactor, ite_eq_right h1, ite_eq_right h2]))

theorem exists_monomial_lift (hk : 0 < k) (m : ℕ)
    (p : Fin (m + 1) → (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Fin (m + 1) → Test k), (∀ t, b t ∈ testBall k) →
      ∀ J : Finset ℤ, (∀ t, (b t).support ⊆ J) → ∀ v : HorizontalSpace k,
      ∃ a : ℤ → AuxiliarySpace k,
        (∀ x, ∑ j ∈ J, (auxiliaryField hk j).synthesis hk (a j) x =
          (∏ t, inner ℝ (gradientField hk (b t) x) (horizontalEquiv k (p t))) • v) ∧
        ∀ j, ‖a j‖ ≤ C * ‖v‖ * ∑ t, ‖b t j‖ := by
  choose K hK0 hK using fun s => exists_product_lift hk (p s) (m + 1)
  choose D hD1 hD using fun t =>
    norm_iteratedFDeriv_partialComponent_le_uniform hk (p t) (derivOrder k)
  set B := 1 + ∑ t, D t with hB
  have hD0 : ∀ t, 0 ≤ D t := fun t => zero_le_one.trans (hD1 t)
  have hDB : ∀ t, D t ≤ B := fun t => by
    have := Finset.single_le_sum (f := D) (fun t _ => hD0 t) (Finset.mem_univ t)
    linarith
  have hB1 : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun t _ => hD0 t)
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  set K' := ∑ s, K s
  have hKK : ∀ s, K s ≤ K' := fun s =>
    Finset.single_le_sum (f := K) (fun s _ => hK0 s) (Finset.mem_univ s)
  have hK'0 : 0 ≤ K' := Finset.sum_nonneg fun s _ => hK0 s
  refine ⟨K' * B ^ (m + 1), by positivity, fun b hb J hJ v => ?_⟩
  have hlift : ∀ (j : ℤ) (s : Fin (m + 1)), ∃ a : AuxiliarySpace k,
      (∀ x, (auxiliaryField hk j).synthesis hk a x =
        (layerComponent j (p s) (b s j) x * ∏ t, monomialFactor b p j s t x) • v) ∧
      ‖a‖ ≤ K s * B ^ (m + 1) * ‖b s j‖ * ‖v‖ := by
    intro j s
    refine hK s j (b s j) (monomialFactor b p j s) B hB0 (fun t => ?_) (fun t ζ => ?_)
      (fun t ζ w hw i hi => ?_) v
    · rcases monomialFactor_eq b p j s t with h | h | h <;> rw [h]
      · exact contDiff_coordRep_partialComponent hk _ _ _
      · exact contDiff_coordRep_partialComponent hk _ _ _
      · exact contDiff_const
    · rcases monomialFactor_eq b p j s t with h | h | h <;> rw [h]
      · exact contDiff_partialComponent hk _ _ _ _ ζ
      · exact contDiff_partialComponent hk _ _ _ _ ζ
      · exact contDiff_const
    · rcases monomialFactor_eq b p j s t with h | h | h <;> rw [h]
      · exact (hD t (b t) (hb t) (j - 1) j ζ w (by omega) hw i hi).trans (hDB t)
      · exact (hD t (b t) (hb t) j j ζ w le_rfl hw i hi).trans (hDB t)
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · rw [norm_iteratedFDeriv_zero, norm_one]
          exact hB1
        · rw [iteratedFDeriv_const_of_ne hi0.ne', Pi.zero_apply, norm_zero]
          exact hB0
  choose a ha hna using hlift
  refine ⟨fun j => ∑ s, a j s, fun x => ?_, fun j => ?_⟩
  · have e1 : ∀ j, (auxiliaryField hk j).synthesis hk (∑ s, a j s) x =
        ∑ s, (auxiliaryField hk j).synthesis hk (a j s) x := fun j => by
      rw [OperatorField.synthesis_apply, map_sum]
      rfl
    simp_rw [e1, ha, ← Finset.sum_smul]
    congr 1
    have e2 : ∀ j, ∑ s, layerComponent j (p s) (b s j) x * ∏ t, monomialFactor b p j s t x =
        ∏ t, ∑ i ∈ J with i ≤ j, layerComponent i (p t) (b t i) x -
          ∏ t, ∑ i ∈ J with i ≤ j - 1, layerComponent i (p t) (b t i) x := fun j => by
      rw [prod_sub_prod_eq_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← partialComponent_eq_sum hk (hJ s), ← partialComponent_eq_sum hk (hJ s),
        partialComponent_sub hk]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      unfold monomialFactor
      split_ifs
      · exact partialComponent_eq_sum hk (hJ t) _ _ _
      · exact partialComponent_eq_sum hk (hJ t) _ _ _
      · rfl
    simp_rw [e2]
    rw [sum_prod_partial_sub]
    exact Finset.prod_congr rfl fun t _ => (inner_gradientField_eq_sum_of_subset hk (hJ t) _ x).symm
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => (hna j s).trans ?_
    have := norm_nonneg (b s j)
    have := norm_nonneg v
    calc K s * B ^ (m + 1) * ‖b s j‖ * ‖v‖ ≤ K' * B ^ (m + 1) * ‖b s j‖ * ‖v‖ := by
          gcongr
          exact hKK s
      _ = K' * B ^ (m + 1) * ‖v‖ * ‖b s j‖ := by ring

theorem exists_monomial_bound (hk : 0 < k) (m : ℕ)
    (p : Fin (m + 1) → (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Fin (m + 1) → Test k), (∀ t, b t ∈ testBall k) →
      ∀ J : Finset ℤ, (∀ t, (b t).support ⊆ J) → ∀ (v : HorizontalSpace k)
      (G : HorizontalFields k),
      (∀ x, G x = (∏ t, inner ℝ (gradientField hk (b t) x) (horizontalEquiv k (p t))) • v) →
      ∀ Λ : StrongDual ℝ (HorizontalFields k), |Λ G| ≤ C * ‖v‖ * √(auxiliaryEnergy hk J Λ) := by
  obtain ⟨C, hC0, hC⟩ := exists_monomial_lift hk m p
  refine ⟨C * (m + 1), by positivity, fun b hb J hJ v G hG Λ => ?_⟩
  obtain ⟨a, ha, hna⟩ := hC b hb J hJ v
  have hGs : G = ∑ j ∈ J, (auxiliaryField hk j).synthesis hk (a j) := by
    ext x : 1
    rw [hG, sum_apply_fields, ha]
  set T := fun j => auxiliaryTransform hk j Λ
  set y := fun j => ∑ t, ‖b t j‖
  have hy : ∑ j ∈ J, y j ^ 2 ≤ (m + 1) * (m + 1) := by
    calc ∑ j ∈ J, y j ^ 2 ≤ ∑ j ∈ J, (m + 1) * ∑ t, ‖b t j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun t => ‖b t j‖)
          simpa [y] using this
      _ = (m + 1) * ∑ t, ∑ j ∈ J, ‖b t j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (m + 1) * ∑ _t : Fin (m + 1), (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
          rw [← testNormSq_eq_sum (b t) (hJ t)]
          exact testNormSq_le_one hk (hb t)
      _ = (m + 1) * (m + 1) := by simp
  have h1 : |Λ G| ≤ ∑ j ∈ J, ‖T j‖ * (C * ‖v‖ * y j) := by
    rw [hGs, map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← OperatorField.inner_transform]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hna j) (norm_nonneg _))
  have h2 : ∑ j ∈ J, ‖T j‖ * (C * ‖v‖ * y j) = C * ‖v‖ * ∑ j ∈ J, ‖T j‖ * y j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 := Real.sum_mul_le_sqrt_mul_sqrt J (fun j => ‖T j‖) y
  have h4 : √(∑ j ∈ J, y j ^ 2) ≤ m + 1 := by
    rw [show ((m : ℝ) + 1) = √(((m : ℝ) + 1) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hE : ∑ j ∈ J, ‖T j‖ ^ 2 = auxiliaryEnergy hk J Λ := rfl
  rw [hE] at h3
  calc |Λ G| ≤ C * ‖v‖ * ∑ j ∈ J, ‖T j‖ * y j := h1.trans h2.le
    _ ≤ C * ‖v‖ * (√(auxiliaryEnergy hk J Λ) * (m + 1)) := by
        refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
    _ = C * (m + 1) * ‖v‖ * √(auxiliaryEnergy hk J Λ) := by ring

end

end B0197

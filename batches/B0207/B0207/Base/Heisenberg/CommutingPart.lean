module

public import B0207.Base.Heisenberg.PathIntegral
public import B0207.Base.Operator.SpectralPartition
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

@[expose] public section

namespace B0207

open MeasureTheory Set ComplexConjugate ContinuousLinearMap
open scoped ContDiff ComplexOrder InnerProductSpace

section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem nonneg_abs_smul_sub_smul_mul {E X : A} {γ : ℝ} (h1 : 0 ≤ γ • E - X * E)
    (h2 : 0 ≤ X * E + γ • E) (t : ℝ) :
    0 ≤ (|t| * γ) • E - (t • X) * E ∧ 0 ≤ (t • X) * E + (|t| * γ) • E := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    constructor
    · have := smul_nonneg ht h1
      rwa [smul_sub, smul_smul, ← smul_mul_assoc] at this
    · have := smul_nonneg ht h2
      rwa [smul_add, smul_smul, ← smul_mul_assoc] at this
  · rw [abs_of_nonpos ht]
    have ht' : 0 ≤ -t := neg_nonneg.2 ht
    constructor
    · have e : (-t * γ) • E - (t • X) * E = (-t) • (X * E + γ • E) := by
        simp only [smul_add, smul_smul, smul_mul_assoc, neg_smul, neg_mul]
        abel
      rw [e]
      exact smul_nonneg ht' h2
    · have e : (t • X) * E + (-t * γ) • E = (-t) • (γ • E - X * E) := by
        simp only [smul_sub, smul_smul, smul_mul_assoc, neg_smul, neg_mul]
        abel
      rw [e]
      exact smul_nonneg ht' h1

theorem nonneg_abs_add_smul_sub_mul {E X Y : A} {γ : ℝ} (h1 : 0 ≤ γ • E - X * E)
    (h2 : 0 ≤ X * E + γ • E) (h3 : 0 ≤ γ • E - Y * E) (h4 : 0 ≤ Y * E + γ • E) (s t : ℝ) :
    0 ≤ ((|s| + |t|) * γ) • E - (s • X + t • Y) * E ∧
      0 ≤ (s • X + t • Y) * E + ((|s| + |t|) * γ) • E := by
  obtain ⟨k1, k2⟩ := nonneg_abs_smul_sub_smul_mul h1 h2 s
  obtain ⟨k3, k4⟩ := nonneg_abs_smul_sub_smul_mul h3 h4 t
  constructor
  · have := add_nonneg k1 k3
    convert this using 1
    simp only [add_mul, add_smul]
    abel
  · have := add_nonneg k2 k4
    convert this using 1
    simp only [add_mul, add_smul]
    abel

end

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem continuous_re_inner_mul_apply (ξ : H) (X : H →L[ℂ] H) :
    Continuous fun T : H →L[ℂ] H => (⟪ξ, (X * T) ξ⟫_ℂ).re := by
  have h := Complex.continuous_re.comp (((innerSL ℂ ξ).comp
    (ContinuousLinearMap.apply ℂ H ξ)).comp (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) X)).continuous
  exact h

theorem exists_partition_of_commute [CompleteSpace H] {X : Fin 2 → H →L[ℂ] H}
    (hX : ∀ i, IsSelfAdjoint (X i)) (hX1 : ∀ i, ‖X i‖ ≤ 1) {P : H →L[ℂ] H}
    (hP : IsStarProjection P) (hXP : ∀ i, Commute (X i) P)
    (hcomm : ∀ i j, X i * X j * P = X j * X i * P) {γ : ℝ} (hγ : 0 < γ) :
    ∃ (n : ℕ) (E : Fin n → H →L[ℂ] H) (a : Fin n → Fin 2 → ℝ), (∀ k, 0 ≤ E k) ∧
      ∑ k, E k = P ∧ (∀ k i, |a k i| ≤ 1) ∧
      (∀ k i, 0 ≤ γ • E k - (X i - algebraMap ℝ _ (a k i)) * E k ∧
        0 ≤ (X i - algebraMap ℝ _ (a k i)) * E k + γ • E k) ∧
      ∀ k T, (∀ i, Commute T (X i * P)) → Commute T P → Commute T (E k) := by
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hXXP : ∀ i j, Commute (X i) (X j * P) := fun i j => by
    calc X i * (X j * P) = X i * X j * P := (mul_assoc _ _ _).symm
      _ = X j * X i * P := hcomm i j
      _ = X j * (P * X i) := by rw [mul_assoc, (hXP i).eq]
      _ = X j * P * X i := (mul_assoc _ _ _).symm
  have hR : ∀ i, IsSelfAdjoint (X i * P) := fun i =>
    ((hX i).commute_iff hP.isSelfAdjoint).mp (hXP i)
  have hR1 : ∀ i, ‖X i * P‖ ≤ 1 := fun i =>
    calc ‖X i * P‖ ≤ ‖X i‖ * ‖P‖ := norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (hX1 i) (IsStarProjection.norm_le P hP) (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  have hPR : ∀ i, Commute P (X i * P) := fun i => (hXP i).symm.mul_right (Commute.refl P)
  have hRR : ∀ i j, Commute (X i * P) (X j * P) := fun i j => (hXXP i j).mul_left (hPR j)
  obtain ⟨n, E, a, hE0, hEs, ha, hEb, hEc⟩ :=
    exists_joint_partition 2 (fun i => X i * P) hR hR1 hRR P hP.nonneg hPR hγ
  have hEP : ∀ k, Commute P (E k) := fun k => hEc k P hPR (Commute.refl P)
  refine ⟨n, fun k => E k * P, a, fun k => Commute.mul_nonneg (hE0 k) hP.nonneg (hEP k).symm,
    ?_, ha, fun k i => ?_, fun k T hT hTP => ?_⟩
  · rw [← Finset.sum_mul, hEs, hPP]
  · have hY : Commute (X i * P - algebraMap ℝ _ (a k i)) P :=
      ((hPR i).symm).sub_left (Algebra.commute_algebraMap_left _ _)
    have hYE : Commute ((X i * P - algebraMap ℝ _ (a k i)) * E k) P := hY.mul_left (hEP k).symm
    have hPP' : E k * P * P = E k * P := by rw [mul_assoc, hPP]
    have e : (X i - algebraMap ℝ _ (a k i)) * (E k * P) =
        ((X i * P - algebraMap ℝ _ (a k i)) * E k) * P := by
      simp only [sub_mul, mul_assoc]
      rw [← mul_assoc P (E k) P, (hEP k).eq, hPP']
    have hb := hEb k i
    constructor
    · rw [e, ← smul_mul_assoc, ← sub_mul]
      exact Commute.mul_nonneg hb.1 hP.nonneg ((((hEP k).symm).smul_left γ).sub_left hYE)
    · rw [e, ← smul_mul_assoc, ← add_mul]
      exact Commute.mul_nonneg hb.2 hP.nonneg (hYE.add_left (((hEP k).symm).smul_left γ))
  · exact (hEc k T hT hTP).mul_right hTP

end

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {F : ℝ × ℝ × ℝ → StrongDual ℂ B} {u : Fin 2 → B} {κ : ℝ}

noncomputable def commutatorComplementProjection (hA : ColumnNormAttained F u κ)
    (hF : Continuous F) (hsa : ∀ x b, F x (star b) = conj (F x b)) :
    (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS :=
  1 - commutatorProjection hA hF hsa

variable (hA : ColumnNormAttained F u κ) (hF : Continuous F)
  (hsa : ∀ x b, F x (star b) = conj (F x b))

theorem isStarProjection_commutatorProjection :
    IsStarProjection (commutatorProjection hA hF hsa) :=
  isStarProjection_starProjection

theorem isStarProjection_commutatorComplementProjection :
    IsStarProjection (commutatorComplementProjection hA hF hsa) :=
  (isStarProjection_commutatorProjection hA hF hsa).one_sub

theorem commute_columnRightMul_commutatorProjection (i : Fin 2) :
    Commute (columnRightMul hA hF hsa i) (commutatorProjection hA hF hsa) :=
  commute_starProjection_closedSpanRange_of_mem _ (columnRightMul_mem_columnAlgebra hA hF hsa i)

theorem commute_columnRightMul_commutatorComplementProjection (i : Fin 2) :
    Commute (columnRightMul hA hF hsa i) (commutatorComplementProjection hA hF hsa) :=
  ((Commute.one_right _).sub_right (commute_columnRightMul_commutatorProjection hA hF hsa i))

theorem columnCommutator_mul_commutatorComplementProjection :
    columnCommutator hA hF hsa * commutatorComplementProjection hA hF hsa = 0 := by
  have h1 : commutatorComplementProjection hA hF hsa * columnCommutator hA hF hsa = 0 :=
    one_sub_starProjection_mul_eq_zero _ (mem_singleton _)
  have h2 : Commute (columnCommutator hA hF hsa) (commutatorProjection hA hF hsa) :=
    commute_starProjection_closedSpanRange_of_mem _ (columnCommutator_mem_columnAlgebra hA hF hsa)
  have h3 : Commute (columnCommutator hA hF hsa) (commutatorComplementProjection hA hF hsa) :=
    (Commute.one_right _).sub_right h2
  rw [h3.eq]
  exact h1

theorem commute_columnRightMul_mul_commutatorComplementProjection (i j : Fin 2) :
    Commute (columnRightMul hA hF hsa i)
      (columnRightMul hA hF hsa j * commutatorComplementProjection hA hF hsa) := by
  have hc := columnCommutator_mul_commutatorComplementProjection hA hF hsa
  rw [columnCommutator, sub_mul, sub_eq_zero] at hc
  set P := commutatorComplementProjection hA hF hsa
  have hcomm : ∀ i j : Fin 2, columnRightMul hA hF hsa i * columnRightMul hA hF hsa j * P =
      columnRightMul hA hF hsa j * columnRightMul hA hF hsa i * P := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hc
    · exact hc.symm
    · rfl
  have hP := (commute_columnRightMul_commutatorComplementProjection hA hF hsa i).eq
  calc columnRightMul hA hF hsa i * (columnRightMul hA hF hsa j * P) =
        columnRightMul hA hF hsa i * columnRightMul hA hF hsa j * P := (mul_assoc _ _ _).symm
    _ = columnRightMul hA hF hsa j * columnRightMul hA hF hsa i * P := hcomm i j
    _ = columnRightMul hA hF hsa j * (P * columnRightMul hA hF hsa i) := by
        rw [mul_assoc, hP]
    _ = columnRightMul hA hF hsa j * P * columnRightMul hA hF hsa i := (mul_assoc _ _ _).symm

theorem exists_commuting_partition {γ : ℝ} (hγ : 0 < γ) :
    ∃ (n : ℕ) (E : Fin n → (referenceState hA).GNS →L[ℂ] (referenceState hA).GNS)
      (a : Fin n → Fin 2 → ℝ), (∀ k, 0 ≤ E k) ∧
      ∑ k, E k = commutatorComplementProjection hA hF hsa ∧ (∀ k i, |a k i| ≤ 1) ∧
      (∀ k i, 0 ≤ γ • E k - (columnRightMul hA hF hsa i - algebraMap ℝ _ (a k i)) * E k ∧
        0 ≤ (columnRightMul hA hF hsa i - algebraMap ℝ _ (a k i)) * E k + γ • E k) ∧
      ∀ k T, (∀ i, Commute T (columnRightMul hA hF hsa i *
        commutatorComplementProjection hA hF hsa)) →
        Commute T (commutatorComplementProjection hA hF hsa) → Commute T (E k) := by
  have hc := columnCommutator_mul_commutatorComplementProjection hA hF hsa
  rw [columnCommutator, sub_mul, sub_eq_zero] at hc
  have hcomm : ∀ i j : Fin 2, columnRightMul hA hF hsa i * columnRightMul hA hF hsa j *
      commutatorComplementProjection hA hF hsa = columnRightMul hA hF hsa j *
        columnRightMul hA hF hsa i * commutatorComplementProjection hA hF hsa := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact hc
    · exact hc.symm
    · rfl
  obtain ⟨n, E, a, h1, h2, h3, h4, h5⟩ := exists_partition_of_commute
    (isSelfAdjoint_columnRightMul hA hF hsa) (fun i => norm_gnsRightMul_le _ _ _)
    (isStarProjection_commutatorComplementProjection hA hF hsa)
    (commute_columnRightMul_commutatorComplementProjection hA hF hsa) hcomm hγ
  exact ⟨n, E, a, h1, h2, h3, h4, h5⟩

section

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ρ : A →ₚ[ℂ] ℂ)

theorem norm_vectorFunctional_mul_combination_mul_le {R : Fin 2 → ρ.GNS →L[ℂ] ρ.GNS}
    {E S : ρ.GNS →L[ℂ] ρ.GNS} {a : Fin 2 → ℝ} {γ : ℝ} (hE0 : 0 ≤ E)
    (hEb : ∀ i, 0 ≤ γ • E - (R i - algebraMap ℝ _ (a i)) * E ∧
      0 ≤ (R i - algebraMap ℝ _ (a i)) * E + γ • E)
    (hER : ∀ i, Commute E (R i)) (hEπ : ∀ c, Commute E (ρ.gnsStarAlgHom c))
    (hRπ : ∀ i c, Commute (R i) (ρ.gnsStarAlgHom c)) (hS0 : 0 ≤ S) (hSE : Commute S E)
    (hSR : ∀ i, Commute S (R i)) (hSπ : ∀ c, Commute S (ρ.gnsStarAlgHom c)) (v : ℝ × ℝ) :
    ‖vectorFunctional ρ (E * (((v.1 : ℂ) • R 0 + (v.2 : ℂ) • R 1) * S))‖ ≤
      (|v.1 * a 0 + v.2 * a 1| + (|v.1| + |v.2|) * γ) *
        (⟪gnsCyclicVector ρ, (E * S) (gnsCyclicVector ρ)⟫_ℂ).re := by
  set X := v.1 • (R 0 - algebraMap ℝ _ (a 0)) + v.2 • (R 1 - algebraMap ℝ _ (a 1)) with hXdef
  set c := v.1 * a 0 + v.2 * a 1 with hc
  set d := (|v.1| + |v.2|) * γ with hd
  have hT : (v.1 : ℂ) • R 0 + (v.2 : ℂ) • R 1 = X + c • (1 : ρ.GNS →L[ℂ] ρ.GNS) := by
    simp only [hXdef, hc, Complex.coe_smul, Algebra.algebraMap_eq_smul_one, smul_sub, smul_smul,
      add_smul]
    abel
  have hXπ : ∀ c', Commute X (ρ.gnsStarAlgHom c') := fun c' =>
    (((hRπ 0 c').sub_left (Algebra.commute_algebraMap_left _ _)).smul_left _).add_left
      (((hRπ 1 c').sub_left (Algebra.commute_algebraMap_left _ _)).smul_left _)
  have hXE : Commute X E :=
    ((((hER 0).symm).sub_left (Algebra.commute_algebraMap_left _ _)).smul_left _).add_left
      ((((hER 1).symm).sub_left (Algebra.commute_algebraMap_left _ _)).smul_left _)
  have hSX : Commute S X :=
    (((hSR 0).sub_right (Algebra.commute_algebraMap_right _ _)).smul_right _).add_right
      (((hSR 1).sub_right (Algebra.commute_algebraMap_right _ _)).smul_right _)
  have e : E * (((v.1 : ℂ) • R 0 + (v.2 : ℂ) • R 1) * S) = X * E * S + (c : ℂ) • (E * S) := by
    rw [hT, ← mul_assoc, ← (hXE.add_left ((Commute.one_left E).smul_left c)).eq, add_mul,
      add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, Complex.coe_smul]
  have hES : 0 ≤ E * S := Commute.mul_nonneg hE0 hS0 hSE.symm
  have hESπ : ∀ c', Commute (E * S) (ρ.gnsStarAlgHom c') := fun c' => (hEπ c').mul_left (hSπ c')
  obtain ⟨k1, k2⟩ := nonneg_abs_add_smul_sub_mul (hEb 0).1 (hEb 0).2 (hEb 1).1 (hEb 1).2 v.1 v.2
  have h2 : X * E * S ≤ d • (E * S) := by
    rw [← sub_nonneg, ← smul_mul_assoc, ← sub_mul]
    exact Commute.mul_nonneg k1 hS0 (((hSE.symm).smul_left d).sub_left (hSX.symm.mul_left
      hSE.symm))
  have h1 : -(d • (E * S)) ≤ X * E * S := by
    rw [neg_le_iff_add_nonneg, ← smul_mul_assoc, ← add_mul]
    exact Commute.mul_nonneg k2 hS0 ((hSX.symm.mul_left hSE.symm).add_left
      ((hSE.symm).smul_left d))
  have hb := norm_vectorFunctional_le (fun c' => (hXπ c').mul_left (hEπ c') |>.mul_left (hSπ c'))
    (fun c' => (hESπ c').smul_left d) h1 h2
  have hm := norm_vectorFunctional_of_nonneg hESπ hES
  rw [e, vectorFunctional_add, vectorFunctional_smul]
  calc ‖vectorFunctional ρ (X * E * S) + (c : ℂ) • vectorFunctional ρ (E * S)‖ ≤
        ‖vectorFunctional ρ (X * E * S)‖ + ‖(c : ℂ) • vectorFunctional ρ (E * S)‖ :=
        norm_add_le _ _
    _ ≤ d * (⟪gnsCyclicVector ρ, (E * S) (gnsCyclicVector ρ)⟫_ℂ).re +
        |c| * (⟪gnsCyclicVector ρ, (E * S) (gnsCyclicVector ρ)⟫_ℂ).re := by
        gcongr
        · refine hb.trans (le_of_eq ?_)
          rw [smul_apply, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]
        · rw [norm_smul, hm, Complex.norm_real, Real.norm_eq_abs]
    _ = (|c| + d) * (⟪gnsCyclicVector ρ, (E * S) (gnsCyclicVector ρ)⟫_ℂ).re := by ring

end

end B0207

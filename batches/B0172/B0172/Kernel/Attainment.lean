module

public import B0172.Kernel.FirstVariation
public import B0172.Propeller.Attainment

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem sum_inner_sum_smul_moment (X : Matrix (Fin k) (Fin k) ℝ)
    (y : Fin k → EuclideanSpace ℝ (Fin n)) (A : Fin k → Set (EuclideanSpace ℝ (Fin n))) :
    ∑ c, ⟪y c, ∑ l, X c l • moment (A l)⟫ = ∑ l, ⟪∑ c, X c l • y c, moment (A l)⟫ := by
  simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right]
  exact Finset.sum_comm

theorem exists_isMaximal_kernelValue [NeZero k] (hn : 0 < n) {B : Matrix (Fin k) (Fin k) ℝ}
    (hB : B.PosSemidef) :
    ∃ A : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A ∧
      ∀ A' : Fin k → Set (EuclideanSpace ℝ (Fin n)), IsPartition A' →
        kernelValue B A' ≤ kernelValue B A := by
  obtain ⟨X, hX⟩ := exists_eq_sum_mul_of_posSemidef hB
  obtain ⟨L, hL⟩ : ∃ L : (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → EuclideanSpace ℝ (Fin n),
      L = fun y l ↦ ∑ c, X c l • y c := ⟨_, rfl⟩
  have hLc : Continuous L := by
    rw [hL]
    refine continuous_pi fun l ↦ continuous_finsetSum _ fun c _ ↦ ?_
    exact (continuous_apply c).const_smul (X c l)
  obtain ⟨y, hy, hmax⟩ := (isCompact_unitLists (n := n) (k := k)).exists_isMaxOn
    (unitLists_nonempty hn) (continuous_expectedMaximum.comp hLc).continuousOn
  have hpair : ∀ (y' : Fin k → EuclideanSpace ℝ (Fin n))
      (A'' : Fin k → Set (EuclideanSpace ℝ (Fin n))),
      ∑ c, ⟪y' c, ∑ l, X c l • moment (A'' l)⟫ = ∑ l, ⟪L y' l, moment (A'' l)⟫ := by
    intro y' A''
    rw [hL]
    exact sum_inner_sum_smul_moment X y' A''
  refine ⟨argmaxCell (L y), isPartition_argmaxCell _, fun A' hA' ↦ ?_⟩
  have hV : expectedMaximum (L y) ≤ √(kernelValue B (argmaxCell (L y))) := by
    rw [kernelValue_eq_sum_norm_sq hX]
    have h1 := sum_inner_moment_argmaxCell (L y)
    rw [← hpair] at h1
    rw [expectedMaximum, ← h1]
    exact sum_inner_le_sqrt y _ hy
  have hA'le : √(kernelValue B A') ≤ expectedMaximum (L y) := by
    rw [kernelValue_eq_sum_norm_sq hX]
    obtain ⟨U, hU⟩ : ∃ U : Fin k → EuclideanSpace ℝ (Fin n),
        U = fun c ↦ ∑ l, X c l • moment (A' l) := ⟨_, rfl⟩
    have hU' : ∀ c, ∑ l, X c l • moment (A' l) = U c := fun c ↦ by rw [hU]
    simp_rw [hU']
    have hnn : 0 ≤ ∑ c, ‖U c‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases h0 : ∑ c, ‖U c‖ ^ 2 = 0
    · rw [h0, Real.sqrt_zero]
      exact expectedMaximum_nonneg _
    have hr : 0 < √(∑ c, ‖U c‖ ^ 2) := Real.sqrt_pos.2 (lt_of_le_of_ne hnn (Ne.symm h0))
    set r := √(∑ c, ‖U c‖ ^ 2) with hrdef
    have hr2 : r ^ 2 = ∑ c, ‖U c‖ ^ 2 := Real.sq_sqrt hnn
    have hy' : (fun c ↦ r⁻¹ • U c) ∈ unitLists n k := by
      show ∑ c, ‖r⁻¹ • U c‖ ^ 2 = 1
      simp_rw [norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, Real.norm_eq_abs,
        abs_of_pos hr, inv_pow, ← hr2]
      field_simp
    have h1 : r = ∑ c, ⟪r⁻¹ • U c, U c⟫ := by
      simp_rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← Finset.mul_sum, ← hr2]
      field_simp
    have h2 := sum_inner_moment_le hA' (L fun c ↦ r⁻¹ • U c)
    rw [← hpair] at h2
    simp_rw [hU'] at h2
    rw [← h1] at h2
    exact h2.trans (isMaxOn_iff.1 hmax _ hy')
  have h0 : 0 ≤ kernelValue B A' := by
    rw [kernelValue_eq_sum_norm_sq hX]
    positivity
  have h0' : 0 ≤ kernelValue B (argmaxCell (L y)) := by
    rw [kernelValue_eq_sum_norm_sq hX]
    positivity
  calc kernelValue B A' = √(kernelValue B A') ^ 2 := (Real.sq_sqrt h0).symm
    _ ≤ √(kernelValue B (argmaxCell (L y))) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) (hA'le.trans hV) 2
    _ = kernelValue B (argmaxCell (L y)) := Real.sq_sqrt h0'

end B0172

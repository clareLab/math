module

public import B0206.Mixed.Theorem
public import B0206.Mixed.Statement

@[expose] public section

namespace B0206.Mixed

open Finset

theorem dual_reverse_critical_constant : 3 * 500 * kappa 2 ≤ 8743 := by
  rw [kappa_two]
  nlinarith [sqrt_two_le]

theorem dual_product_constant : (2631 : ℝ) * 8743 ≤ 2.31e7 := by norm_num

theorem forest_dual_critical_lower (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds)
    (hD : Auxiliary.ForestDuality)
    (hDN : Auxiliary.DualCoupleNorms) (T : NormedForest) (hT : T.TransferLE 2) {n : ℕ} (hn : 1 ≤ n)
    (M : Fin n → T.DualFamily) :
    √(∑ i, T.circNorm 2 (M i) ^ 2) ≤
      8743 * √(Real.logb 2 ((n : ℝ) + 1)) * T.circTensor 2 2 n M := by
  have hp : (1 : ℝ) < 2 := one_lt_two
  have hN := isNormFun_circNorm hW hDN T hp
  have hNn := isNormFun_circTensor hW hDN T hp one_le_two n
  have hκ := kappa_pos hp
  have hsq : 0 ≤ √(Real.logb 2 ((n : ℝ) + 1)) := Real.sqrt_nonneg _
  have h := lp_le_of_duality (Mn := T.tensorW 2 2 n) (Forest.pairRight T)
    (isNormFun_wNorm hW hF T hp) hp hκ.le
    (by positivity : (0 : ℝ) ≤ 500 * √(Real.logb 2 ((n : ℝ) + 1))) hN.nonneg hNn.nonneg ?_ ?_ ?_ M
  · rw [← lp_two_eq_sqrt]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (hNn.nonneg M))
    have := dual_reverse_critical_constant
    nlinarith
  · intro μ
    obtain ⟨ℓ, hℓ, hℓf⟩ := exists_dual_vector_of_normFun hN μ
    obtain ⟨f, rfl⟩ := Forest.pairRight_surjective T ℓ
    refine ⟨f, ?_, hℓf⟩
    have h1 := ((hD T hT 2 hp).2.1 f).1
    rw [conj_two] at h1
    have h2 : T.circDual 2 f ≤ 1 := by
      rw [Forest.circDual_eq]
      exact dualOf_le_of hN zero_le_one fun g => by rw [one_mul]; exact hℓ g
    rw [inv_mul_le_iff₀ hκ] at h1
    linarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  · intro fs Φ
    have h1 := le_dualOf_mul hNn (Forest.tensorPairRight T fs) Φ
    rw [← Forest.tensorCircDual_eq] at h1
    have h2 := ((hD T hT 2 hp).2.2.2 2 n hp fs).2
    rw [conj_two] at h2
    calc ∑ i, Forest.pairRight T (fs i) (Φ i) = Forest.tensorPairRight T fs Φ := rfl
      _ ≤ T.tensorCircDual 2 2 n fs * T.circTensor 2 2 n Φ := h1
      _ ≤ 3 * T.tensorW 2 2 n fs * T.circTensor 2 2 n Φ :=
          mul_le_mul_of_nonneg_right h2 (hNn.nonneg Φ)
  · intro fs
    rw [conj_two, lp_two_eq_sqrt]
    exact forest_critical hW hC hF hP T hT hn fs

theorem dual_critical_interpolation (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds)
    (hD : Auxiliary.ForestDuality)
    (hB : Auxiliary.BlockVariationBounds) (hDN : Auxiliary.DualCoupleNorms)
    (hPerm : Auxiliary.MatrixPermanence)
    (hE : Auxiliary.EuclidFromOrtho) : Statements.DualCriticalInterpolation := by
  have hupper : ∀ T : NormedForest, T.TransferLE 2 → ∀ n : ℕ, 1 ≤ n →
      ∀ M : Fin n → T.DualFamily, T.circTensor 2 2 n M ≤
        2631 * √(Real.logb 2 ((n : ℝ) + 1)) * √(∑ i, T.circNorm 2 (M i) ^ 2) := by
    intro T hT n hn M
    rw [← lp_two_eq_sqrt]
    exact forest_dual_critical hW hC hB hDN T hT hn M
  have hortho : ∀ T : HilbertForest, T.toNormed.TransferLE 2 → ∀ n : ℕ, 1 ≤ n →
      OrthoBoundFun (T.toNormed.circNorm 2) n (2.31e7 * Real.logb 2 (n + 1)) := by
    intro T hT n hn U hU x
    have hlg := one_le_logb_two hn
    have hsq : 0 ≤ √(Real.logb 2 ((n : ℝ) + 1)) := Real.sqrt_nonneg _
    have h1 := forest_dual_critical_lower hW hC hF hP hD hDN T.toNormed hT hn
      (matrixTensorLin U x)
    have h2 := circTensor_matrix_le hW hDN T (p := 2) one_le_two le_rfl one_lt_two zero_le_one U
      (orthogonal_matrixNormLE hU) x
    have h3 := hupper T.toNormed hT n hn x
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hss : √(Real.logb 2 ((n : ℝ) + 1)) * √(Real.logb 2 ((n : ℝ) + 1)) =
        Real.logb 2 ((n : ℝ) + 1) := Real.mul_self_sqrt (by linarith)
    have hX : 0 ≤ √(∑ j, T.toNormed.circNorm 2 (x j) ^ 2) := Real.sqrt_nonneg _
    calc √(∑ i, T.toNormed.circNorm 2 (∑ j, U i j • x j) ^ 2)
        = √(∑ i, T.toNormed.circNorm 2 (matrixTensorLin U x i) ^ 2) := rfl
      _ ≤ 8743 * √(Real.logb 2 ((n : ℝ) + 1)) *
          T.toNormed.circTensor 2 2 n (matrixTensorLin U x) := h1
      _ ≤ 8743 * √(Real.logb 2 ((n : ℝ) + 1)) *
          (2631 * √(Real.logb 2 ((n : ℝ) + 1)) * √(∑ j, T.toNormed.circNorm 2 (x j) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [one_mul] at h2
          exact h2.trans h3
      _ = 2631 * 8743 * (√(Real.logb 2 ((n : ℝ) + 1)) * √(Real.logb 2 ((n : ℝ) + 1))) *
          √(∑ j, T.toNormed.circNorm 2 (x j) ^ 2) := by ring
      _ = 2631 * 8743 * Real.logb 2 ((n : ℝ) + 1) *
          √(∑ j, T.toNormed.circNorm 2 (x j) ^ 2) := by rw [hss]
      _ ≤ 2.31e7 * Real.logb 2 ((n : ℝ) + 1) * √(∑ j, T.toNormed.circNorm 2 (x j) ^ 2) := by
          have := dual_product_constant
          gcongr
  refine ⟨fun T hT n hn M => ⟨hupper T hT n hn M,
    forest_dual_critical_lower hW hC hF hP hD hDN T hT hn M⟩, hortho, fun T hT => ?_⟩
  exact subquotient_of_ortho hPerm hE (isNormFun_circNorm hW hDN T.toNormed one_lt_two)
    (fun m hm => hortho T hT m hm)

end B0206.Mixed

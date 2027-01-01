module

public import B0206.Mixed.Instances

@[expose] public section

namespace B0206.Mixed

open Finset

theorem forest_lower (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms)
    (hD : Auxiliary.ForestDuality) (hB : Auxiliary.BlockVariationBounds)
    (hDN : Auxiliary.DualCoupleNorms)
    (T : NormedForest) (hT : T.TransferLE 2) {p s : ℝ} (hp : 1 < p) (hps : p < s) (n : ℕ)
    (F : Fin n → T.Family) :
    (∑ i, T.wNorm p (F i) ^ s) ^ (1 / s) ≤
      3 * cCircRP (conj s) (conj p) * kappa p * T.tensorW p s n F := by
  have hs : 1 < s := by linarith
  have hN := isNormFun_wNorm hW hF T hp
  have hNn := isNormFun_tensorW hW hF T hp hs.le n
  have hκ := kappa_pos hp
  refine lp_le_of_duality (Mn := T.circTensor (conj p) (conj s) n) (Forest.pairLin T)
    (isNormFun_circNorm hW hDN T (conj_gt_one hp)) hs
    hκ.le (cCircRP_pos (conj_gt_one hs) (conj_lt_conj hp hps)).le hN.nonneg hNn.nonneg ?_ ?_ ?_ F
  · intro f
    obtain ⟨ℓ, hℓ, hℓf⟩ := exists_dual_vector_of_normFun hN f
    obtain ⟨μ, rfl⟩ := Forest.pairLin_surjective T ℓ
    refine ⟨μ, ?_, hℓf⟩
    have h1 := ((hD T hT p hp).1 μ).1
    have h2 : T.wDual p μ ≤ 1 := by
      rw [Forest.wDual_eq]
      exact dualOf_le_of hN zero_le_one fun g => by rw [one_mul]; exact hℓ g
    rw [inv_mul_le_iff₀ hκ] at h1
    linarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  · intro μs G
    have h1 := le_dualOf_mul hNn (Forest.tensorPair T μs) G
    rw [← Forest.tensorWDual_eq] at h1
    have h2 := ((hD T hT p hp).2.2.1 s n hs μs).2
    calc ∑ i, Forest.pairLin T (μs i) (G i) = Forest.tensorPair T μs G := rfl
      _ ≤ T.tensorWDual p s n μs * T.tensorW p s n G := h1
      _ ≤ 3 * T.circTensor (conj p) (conj s) n μs * T.tensorW p s n G :=
          mul_le_mul_of_nonneg_right h2 (hNn.nonneg G)
  · intro μs
    exact forest_dual_upper hC hB hDN T hT (conj_gt_one hs) (conj_lt_conj hp hps) n μs

theorem forest_dual_lower (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds)
    (hD : Auxiliary.ForestDuality)
    (hDN : Auxiliary.DualCoupleNorms) (T : NormedForest) (hT : T.TransferLE 2) {p s : ℝ}
    (hp : 1 < p)
    (hps : p < s) (n : ℕ) (M : Fin n → T.DualFamily) :
    (∑ i, T.circNorm p (M i) ^ s) ^ (1 / s) ≤
      3 * cRP (conj s) (conj p) * kappa p * T.circTensor p s n M := by
  have hs : 1 < s := by linarith
  have hN := isNormFun_circNorm hW hDN T hp
  have hNn := isNormFun_circTensor hW hDN T hp hs.le n
  have hκ := kappa_pos hp
  refine lp_le_of_duality (Mn := T.tensorW (conj p) (conj s) n) (Forest.pairRight T)
    (isNormFun_wNorm hW hF T (conj_gt_one hp)) hs
    hκ.le (cRP_pos (conj_gt_one hs) (conj_lt_conj hp hps)).le hN.nonneg hNn.nonneg ?_ ?_ ?_ M
  · intro μ
    obtain ⟨ℓ, hℓ, hℓf⟩ := exists_dual_vector_of_normFun hN μ
    obtain ⟨f, rfl⟩ := Forest.pairRight_surjective T ℓ
    refine ⟨f, ?_, hℓf⟩
    have h1 := ((hD T hT p hp).2.1 f).1
    have h2 : T.circDual p f ≤ 1 := by
      rw [Forest.circDual_eq]
      exact dualOf_le_of hN zero_le_one fun g => by rw [one_mul]; exact hℓ g
    rw [inv_mul_le_iff₀ hκ] at h1
    linarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  · intro fs Φ
    have h1 := le_dualOf_mul hNn (Forest.tensorPairRight T fs) Φ
    rw [← Forest.tensorCircDual_eq] at h1
    have h2 := ((hD T hT p hp).2.2.2 s n hs fs).2
    calc ∑ i, Forest.pairRight T (fs i) (Φ i) = Forest.tensorPairRight T fs Φ := rfl
      _ ≤ T.tensorCircDual p s n fs * T.circTensor p s n Φ := h1
      _ ≤ 3 * T.tensorW (conj p) (conj s) n fs * T.circTensor p s n Φ :=
          mul_le_mul_of_nonneg_right h2 (hNn.nonneg Φ)
  · intro fs
    exact forest_upper hC hF hP T hT (conj_gt_one hs) (conj_lt_conj hp hps) n fs

theorem forest_critical_lower (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hD : Auxiliary.ForestDuality)
    (hB : Auxiliary.BlockVariationBounds)
    (hDN : Auxiliary.DualCoupleNorms) (T : NormedForest) (hT : T.TransferLE 2) {n : ℕ} (hn : 1 ≤ n)
    (F : Fin n → T.Family) :
    √(∑ i, T.wNorm 2 (F i) ^ 2) ≤ 46100 * √(Real.logb 2 ((n : ℝ) + 1)) * T.tensorW 2 2 n F := by
  have hp : (1 : ℝ) < 2 := one_lt_two
  have hN := isNormFun_wNorm hW hF T hp
  have hNn := isNormFun_tensorW hW hF T hp one_le_two n
  have hκ := kappa_pos hp
  have hsq : 0 ≤ √(Real.logb 2 ((n : ℝ) + 1)) := Real.sqrt_nonneg _
  have h := lp_le_of_duality (Forest.pairLin T) (isNormFun_circNorm hW hDN T hp) hp hκ.le
    (by positivity : (0 : ℝ) ≤ 2631 * √(Real.logb 2 ((n : ℝ) + 1))) hN.nonneg hNn.nonneg
    (Mn := T.circTensor 2 2 n) ?_ ?_ ?_ F
  · rw [← lp_two_eq_sqrt]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (hNn.nonneg F))
    have := reverse_critical_constant
    nlinarith
  · intro f
    obtain ⟨ℓ, hℓ, hℓf⟩ := exists_dual_vector_of_normFun hN f
    obtain ⟨μ, rfl⟩ := Forest.pairLin_surjective T ℓ
    refine ⟨μ, ?_, hℓf⟩
    have h1 := ((hD T hT 2 hp).1 μ).1
    rw [conj_two] at h1
    have h2 : T.wDual 2 μ ≤ 1 := by
      rw [Forest.wDual_eq]
      exact dualOf_le_of hN zero_le_one fun g => by rw [one_mul]; exact hℓ g
    rw [inv_mul_le_iff₀ hκ] at h1
    linarith [mul_le_mul_of_nonneg_left h2 hκ.le]
  · intro μs G
    have h1 := le_dualOf_mul hNn (Forest.tensorPair T μs) G
    rw [← Forest.tensorWDual_eq] at h1
    have h2 := ((hD T hT 2 hp).2.2.1 2 n hp μs).2
    rw [conj_two] at h2
    calc ∑ i, Forest.pairLin T (μs i) (G i) = Forest.tensorPair T μs G := rfl
      _ ≤ T.tensorWDual 2 2 n μs * T.tensorW 2 2 n G := h1
      _ ≤ 3 * T.circTensor 2 2 n μs * T.tensorW 2 2 n G :=
          mul_le_mul_of_nonneg_right h2 (hNn.nonneg G)
  · intro μs
    rw [conj_two]
    exact forest_dual_critical hW hC hB hDN T hT hn μs

end B0206.Mixed

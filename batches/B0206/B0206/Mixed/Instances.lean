module

public import B0206.Statements.Auxiliary
public import B0206.Mixed.Pairing
public import B0206.Mixed.Subquotient
public import B0206.Mixed.CriticalExponent

@[expose] public section

namespace B0206.Mixed

open Finset

theorem conj_gt_one {p : ℝ} (hp : 1 < p) : 1 < conj p := by
  unfold conj
  rw [one_lt_div (by linarith)]
  linarith

theorem conj_conj {p : ℝ} (hp : 1 < p) : conj (conj p) = p := by
  unfold conj
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p / (p - 1) - 1 = 1 / (p - 1) := by field_simp; ring
  rw [h2]
  field_simp

theorem conj_lt_conj {a b : ℝ} (ha : 1 < a) (hab : a < b) : conj b < conj a := by
  unfold conj
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem conj_two : conj 2 = 2 := by norm_num [conj]

theorem cCirc_pos {r : ℝ} (hr : 1 < r) : 0 < cCirc r := by
  unfold cCirc
  have hr0 : 0 < r := by linarith
  have h1 : (2 : ℝ) ^ (-1 / r) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hr0)
  have h2 : 0 < (10 : ℝ) ^ (1 - 1 / r) := Real.rpow_pos_of_pos (by norm_num) _
  have h3 : 0 < 1 - (2 : ℝ) ^ (-1 / r) := by linarith
  positivity

theorem geometric_terms_pos {r p : ℝ} (hr : 1 < r) (hrp : r < p) :
    0 < (1 - (2 : ℝ) ^ (-1 / p))⁻¹ ∧ 0 < (2 : ℝ) ^ (1 / r - 1 / p) - 1 := by
  have hr0 : 0 < r := by linarith
  have hp0 : 0 < p := by linarith
  have h1 : (2 : ℝ) ^ (-1 / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num) hp0)
  have hδ : 0 < 1 / r - 1 / p := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt hr0 hrp
  have h2 : 1 < (2 : ℝ) ^ (1 / r - 1 / p) := Real.one_lt_rpow (by norm_num) hδ
  exact ⟨inv_pos.2 (by linarith), by linarith⟩

theorem cRP_pos {r p : ℝ} (hr : 1 < r) (hrp : r < p) : 0 < cRP r p := by
  unfold cRP
  obtain ⟨h1, h2⟩ := geometric_terms_pos hr hrp
  have := kappa_pos hr
  positivity

theorem cCircRP_pos {r p : ℝ} (hr : 1 < r) (hrp : r < p) : 0 < cCircRP r p := by
  unfold cCircRP
  obtain ⟨h1, h2⟩ := geometric_terms_pos hr hrp
  have := kappa_pos hr
  have := cCirc_pos hr
  positivity

theorem cRP_eq (r p : ℝ) : cRP r p =
    3 * ((1 - (2 : ℝ) ^ (-1 / p))⁻¹ + 4 * 4 * kappa r / ((2 : ℝ) ^ (1 / r - 1 / p) - 1)) := by
  unfold cRP
  ring

theorem critical_numeric_bound {c₀ K : ℝ} (hK : 3 * (2 * (1 + √2) + K * √3) ≤ c₀) (hK0 : 0 ≤ K)
    {n : ℕ} (hn : 1 ≤ n) :
    3 * (2 * (1 + √2) + K * √(((Nat.log 2 n + 1 : ℕ) : ℝ) + 1)) ≤
      c₀ * √(Real.logb 2 ((n : ℝ) + 1)) := by
  have hlg := one_le_logb_two hn
  have hL := log_succ_add_one_le hn
  have hs : √(((Nat.log 2 n + 1 : ℕ) : ℝ) + 1) ≤ √3 * √(Real.logb 2 ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hL
  have h1 : 1 ≤ √(Real.logb 2 ((n : ℝ) + 1)) := by
    have := Real.sqrt_le_sqrt hlg
    rwa [Real.sqrt_one] at this
  have h2 : 0 ≤ 1 + √2 := by positivity
  calc 3 * (2 * (1 + √2) + K * √(((Nat.log 2 n + 1 : ℕ) : ℝ) + 1))
      ≤ 3 * (2 * (1 + √2) * √(Real.logb 2 ((n : ℝ) + 1)) +
          K * (√3 * √(Real.logb 2 ((n : ℝ) + 1)))) := by
        have e1 : 2 * (1 + √2) ≤ 2 * (1 + √2) * √(Real.logb 2 ((n : ℝ) + 1)) := by nlinarith
        have e2 := mul_le_mul_of_nonneg_left hs hK0
        linarith
    _ = 3 * (2 * (1 + √2) + K * √3) * √(Real.logb 2 ((n : ℝ) + 1)) := by ring
    _ ≤ c₀ * √(Real.logb 2 ((n : ℝ) + 1)) := by gcongr

theorem lp_two_eq_sqrt {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    (∑ i, x i ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = √(∑ i, x i ^ 2) := by
  simp_rw [Real.rpow_two]
  rw [Real.sqrt_eq_rpow]

section Instances

theorem isNormFun_wNorm (hW : Auxiliary.WNormIsNorm) (hF : Auxiliary.ForestCoupleNorms)
    (T : NormedForest)
    {p : ℝ} (hp : 1 < p) :
    IsNormFun (T.wNorm p) :=
  (hW T.Family T.normA T.normB (hF T).1 (hF T).2.1 p hp).1

theorem isNormFun_tensorW (hW : Auxiliary.WNormIsNorm) (hF : Auxiliary.ForestCoupleNorms)
    (T : NormedForest)
    {p r : ℝ} (hp : 1 < p)
    (hr : 1 ≤ r) (n : ℕ) : IsNormFun (T.tensorW p r n) :=
  (hW (Fin n → T.Family) (T.tensorA r n) (T.tensorB r n) ((hF T).2.2 r hr n).1
    ((hF T).2.2 r hr n).2 p hp).1

theorem isNormFun_circNorm (hW : Auxiliary.WNormIsNorm) (hDN : Auxiliary.DualCoupleNorms)
    (T : NormedForest)
    {p : ℝ} (hp : 1 < p) :
    IsNormFun (T.circNorm p) :=
  (hW T.DualFamily T.dualA T.dualB (hDN T).1 (hDN T).2.1 p hp).1

theorem isNormFun_circTensor (hW : Auxiliary.WNormIsNorm) (hDN : Auxiliary.DualCoupleNorms)
    (T : NormedForest)
    {p r : ℝ}
    (hp : 1 < p) (hr : 1 ≤ r) (n : ℕ) : IsNormFun (T.circTensor p r n) :=
  (hW (Fin n → T.DualFamily) (T.dualTensorA r n) (T.dualTensorB r n) ((hDN T).2.2 r hr n).1
    ((hDN T).2.2 r hr n).2 p hp).1

theorem forest_upper (hC : Auxiliary.CoupleEquivalence) (hF : Auxiliary.ForestCoupleNorms)
    (hP : Auxiliary.PathVariationBounds) (T : NormedForest) (hT : T.TransferLE 2) {r p : ℝ}
    (hr : 1 < r)
    (hrp : r < p) (n : ℕ) (F : Fin n → T.Family) :
    T.tensorW p r n F ≤ cRP r p * (∑ i, T.wNorm p (F i) ^ r) ^ (1 / r) := by
  obtain ⟨hA, hBB, hAB⟩ := hF T
  obtain ⟨V, hV0, hV1, hVK, hVn⟩ := hP T hT r hr
  have h := kNorm_tensor_le (c := 4) hr hrp (by norm_num) hA hBB (hAB r hr.le n).1
    (hAB r hr.le n).2 (Forest.tensorB_le T (by linarith) n) (V₁ := fun f => V 1 (fun _ => f))
    (Vn := V n) (fun f => hV0 1 _) hV1 (fun F t ht => hVK n F t ht) (hVn n)
    (hC T.Family T.normA T.normB hA hBB r hr).1
    (hC T.Family T.normA T.normB hA hBB p (by linarith)).2 F
  rw [cRP_eq]
  exact h

theorem forest_dual_upper (hC : Auxiliary.CoupleEquivalence) (hB : Auxiliary.BlockVariationBounds)
    (hDN : Auxiliary.DualCoupleNorms) (T : NormedForest) (hT : T.TransferLE 2) {r p : ℝ}
    (hr : 1 < r)
    (hrp : r < p) (n : ℕ) (M : Fin n → T.DualFamily) :
    T.circTensor p r n M ≤ cCircRP r p * (∑ i, T.circNorm p (M i) ^ r) ^ (1 / r) := by
  obtain ⟨hA, hBB, hAB⟩ := hDN T
  obtain ⟨V, hV0, hV1, hVK, hVn⟩ := hB T hT r hr
  exact kNorm_tensor_le (c := cCirc r) hr hrp (cCirc_pos hr).le hA hBB (hAB r hr.le n).1
    (hAB r hr.le n).2 (Forest.dualTensorB_le T (by linarith) n)
    (V₁ := fun μ => V 1 (fun _ => μ)) (Vn := V n) (fun f => hV0 1 _) hV1
    (fun M t ht => hVK n M t ht) (hVn n) (hC T.DualFamily T.dualA T.dualB hA hBB r hr).1
    (hC T.DualFamily T.dualA T.dualB hA hBB p (by linarith)).2 M

theorem forest_critical (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hF : Auxiliary.ForestCoupleNorms) (hP : Auxiliary.PathVariationBounds) (T : NormedForest)
    (hT : T.TransferLE 2) {n : ℕ} (hn : 1 ≤ n)
    (F : Fin n → T.Family) :
    T.tensorW 2 2 n F ≤
      500 * √(Real.logb 2 ((n : ℝ) + 1)) * √(∑ i, T.wNorm 2 (F i) ^ 2) := by
  obtain ⟨hA, hBB, hAB⟩ := hF T
  obtain ⟨V, hV0, hV1, hVK, hVn⟩ := hP T hT 2 (by norm_num)
  have h := kNorm_tensor_le_critical (c := 4) (by norm_num) hA hBB hn
    (hAB 2 (by norm_num) n).1 (hAB 2 (by norm_num) n).2 (Forest.tensorB_le T (by norm_num) n)
    (Forest.tensorA_le_sum T (by norm_num) n) (V₁ := fun f => V 1 (fun _ => f)) (Vn := V n)
    (fun f => hV0 1 _) hV1 (fun F t ht => hVK n F t ht) (hVn n)
    (hC T.Family T.normA T.normB hA hBB 2 (by norm_num)).1
    (hC T.Family T.normA T.normB hA hBB 2 (by norm_num)).2 F
  have hnum := critical_numeric_bound (K := 4 * 4 * kappa 2) primal_critical_constant
    (by have := kappa_pos (by norm_num : (1 : ℝ) < 2); positivity) hn
  have hs0 : 0 ≤ (∑ i, T.wNorm 2 (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := Real.rpow_nonneg
    (sum_nonneg fun i _ => Real.rpow_nonneg ((isNormFun_wNorm hW hF T one_lt_two).nonneg _) _) _
  calc T.tensorW 2 2 n F ≤ _ := h
    _ ≤ 500 * √(Real.logb 2 ((n : ℝ) + 1)) *
        (∑ i, T.wNorm 2 (F i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := mul_le_mul_of_nonneg_right hnum hs0
    _ = _ := by rw [lp_two_eq_sqrt]

theorem forest_dual_critical (hW : Auxiliary.WNormIsNorm) (hC : Auxiliary.CoupleEquivalence)
    (hB : Auxiliary.BlockVariationBounds) (hDN : Auxiliary.DualCoupleNorms) (T : NormedForest)
    (hT : T.TransferLE 2) {n : ℕ} (hn : 1 ≤ n)
    (M : Fin n → T.DualFamily) :
    T.circTensor 2 2 n M ≤
      2631 * √(Real.logb 2 ((n : ℝ) + 1)) *
        (∑ i, T.circNorm 2 (M i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
  obtain ⟨hA, hBB, hAB⟩ := hDN T
  obtain ⟨V, hV0, hV1, hVK, hVn⟩ := hB T hT 2 (by norm_num)
  have h := kNorm_tensor_le_critical (c := cCirc 2) (cCirc_pos (by norm_num)).le hA hBB hn
    (hAB 2 (by norm_num) n).1 (hAB 2 (by norm_num) n).2
    (Forest.dualTensorB_le T (by norm_num) n) (Forest.dualTensorA_le_sum T (by norm_num) n)
    (V₁ := fun μ => V 1 (fun _ => μ)) (Vn := V n) (fun f => hV0 1 _) hV1
    (fun M t ht => hVK n M t ht) (hVn n)
    (hC T.DualFamily T.dualA T.dualB hA hBB 2 (by norm_num)).1
    (hC T.DualFamily T.dualA T.dualB hA hBB 2 (by norm_num)).2 M
  have hnum := critical_numeric_bound (K := 4 * cCirc 2 * kappa 2) dual_critical_constant
    (by have := kappa_pos (by norm_num : (1 : ℝ) < 2); have := cCirc_pos (by norm_num :
      (1 : ℝ) < 2); positivity) hn
  have hs0 : 0 ≤ (∑ i, T.circNorm 2 (M i) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := Real.rpow_nonneg
    (sum_nonneg fun i _ =>
      Real.rpow_nonneg ((isNormFun_circNorm hW hDN T one_lt_two).nonneg _) _) _
  exact h.trans (mul_le_mul_of_nonneg_right hnum hs0)

end Instances

end B0206.Mixed

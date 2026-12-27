module

public import B0172.Propeller.Value
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0172

open Real
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem sq_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (√x - √y) ^ 2 ≤ (x - y) ^ 2 / y := by
  have hsx := Real.sqrt_nonneg x
  have hsy := Real.sqrt_pos.2 hy
  have h1 : (√x - √y) * (√x + √y) = x - y := by
    rw [show (√x - √y) * (√x + √y) = √x ^ 2 - √y ^ 2 by ring, Real.sq_sqrt hx, Real.sq_sqrt hy.le]
  have h2 : y ≤ (√x + √y) ^ 2 := by nlinarith [Real.sq_sqrt hy.le]
  rw [le_div_iff₀ hy, ← h1, mul_pow]
  exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

theorem phi_zero_bounds : 1 / 3 ≤ phi 0 ∧ phi 0 ≤ 1 / 2 := by
  have hπ := pi_gt_three
  have hπ2 := pi_lt_d2
  have hφ2 := phi_zero_sq
  have hφ0 := phi_pos 0
  have h9 : (1 : ℝ) / 9 ≤ 1 / (2 * π) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h4 : 1 / (2 * π) ≤ (1 : ℝ) / 4 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor <;> nlinarith

theorem frame_first_error_le {a κ K G₀ G₀₁ : ℝ} (hκ0 : 0 < κ) (hκ2 : κ ^ 2 = K) (ha0 : 0 < a)
    (ha : K / 4 ≤ a ^ 2) (hE0 : (a - κ) ^ 2 ≤ (G₀ - K) ^ 2 / K) :
    (G₀₁ / a + κ / 2) ^ 2 ≤ 8 * (G₀₁ + K / 2) ^ 2 / K + 2 * (G₀ - K) ^ 2 / K := by
  have hK : 0 < K := by rw [← hκ2]; positivity
  have hαa : G₀₁ / a * a = G₀₁ := by field_simp
  have e : (G₀₁ / a + κ / 2) * a = (G₀₁ + K / 2) + κ / 2 * (a - κ) := by
    rw [add_mul, hαa, ← hκ2]; ring
  have hsq : ((G₀₁ / a + κ / 2) * a) ^ 2 ≤
      2 * (G₀₁ + K / 2) ^ 2 + 2 * (κ / 2) ^ 2 * (a - κ) ^ 2 := by
    rw [e]; nlinarith [sq_nonneg ((G₀₁ + K / 2) - κ / 2 * (a - κ))]
  have hlow : (G₀₁ / a + κ / 2) ^ 2 * (K / 4) ≤ ((G₀₁ / a + κ / 2) * a) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
  have h3 : (κ / 2) ^ 2 * (a - κ) ^ 2 ≤ K / 4 * ((G₀ - K) ^ 2 / K) := by
    have e1 : (κ / 2) ^ 2 = K / 4 := by rw [div_pow, hκ2]; norm_num
    rw [e1]
    exact mul_le_mul_of_nonneg_left hE0 (by positivity)
  have h5 : K / 4 * ((G₀ - K) ^ 2 / K) = (G₀ - K) ^ 2 / 4 := by field_simp
  have h4 : (G₀₁ / a + κ / 2) ^ 2 * (K / 4) ≤ 2 * (G₀₁ + K / 2) ^ 2 + (G₀ - K) ^ 2 / 2 := by
    linarith
  have h6 : 2 * (G₀₁ + K / 2) ^ 2 + (G₀ - K) ^ 2 / 2 =
      (8 * (G₀₁ + K / 2) ^ 2 / K + 2 * (G₀ - K) ^ 2 / K) * (K / 4) := by
    field_simp
    ring
  rw [h6] at h4
  exact le_of_mul_le_mul_right h4 (by positivity)

theorem frame_second_error_le {α κ K G₁ : ℝ} (hκ0 : 0 < κ) (hκ2 : κ ^ 2 = K)
    (hα : |α + κ / 2| ≤ κ / 20) (h1 : |G₁ - K| ≤ K / 64) :
    0 < G₁ - α ^ 2 ∧ (√(G₁ - α ^ 2) - √3 * κ / 2) ^ 2 ≤
      8 / 3 * (G₁ - K) ^ 2 / K + 11 * (α + κ / 2) ^ 2 := by
  have hK : 0 < K := by rw [← hκ2]; positivity
  have hβd : G₁ - α ^ 2 - 3 * K / 4 = (G₁ - K) - (α + κ / 2) * (α - κ / 2) := by
    rw [← hκ2]; ring
  have hb : |α - κ / 2| ≤ 2 * κ := by
    rw [abs_le] at hα ⊢; constructor <;> linarith
  have hβabs : |G₁ - α ^ 2 - 3 * K / 4| ≤ |G₁ - K| + 2 * κ * |α + κ / 2| := by
    rw [hβd]
    calc |(G₁ - K) - (α + κ / 2) * (α - κ / 2)| ≤ |G₁ - K| + |α + κ / 2| * |α - κ / 2| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ |G₁ - K| + |α + κ / 2| * (2 * κ) := by gcongr
      _ = _ := by ring
  have hβpos : 0 < G₁ - α ^ 2 := by
    have : |G₁ - α ^ 2 - 3 * K / 4| ≤ K / 64 + 2 * κ * (κ / 20) := by
      calc _ ≤ |G₁ - K| + 2 * κ * |α + κ / 2| := hβabs
        _ ≤ K / 64 + 2 * κ * (κ / 20) := by gcongr
    rw [show 2 * κ * (κ / 20) = κ ^ 2 / 10 by ring, hκ2] at this
    have h3 := (abs_le.1 this).1
    linarith
  refine ⟨hβpos, ?_⟩
  have h34 : (√3 * κ / 2) ^ 2 = 3 * K / 4 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), hκ2]; ring
  have hE2 : (√(G₁ - α ^ 2) - √3 * κ / 2) ^ 2 ≤ (G₁ - α ^ 2 - 3 * K / 4) ^ 2 / (3 * K / 4) := by
    have e : √3 * κ / 2 = √(3 * K / 4) := by
      rw [← h34, Real.sqrt_sq (by positivity)]
    rw [e]
    exact sq_sqrt_sub_sqrt_le hβpos.le (by positivity)
  have hE2' : (G₁ - α ^ 2 - 3 * K / 4) ^ 2 ≤ 2 * (G₁ - K) ^ 2 + 8 * K * (α + κ / 2) ^ 2 := by
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hβabs 2
    rw [sq_abs] at h4
    have h5 : (|G₁ - K| + 2 * κ * |α + κ / 2|) ^ 2 ≤
        2 * |G₁ - K| ^ 2 + 2 * (2 * κ * |α + κ / 2|) ^ 2 := by
      nlinarith [sq_nonneg (|G₁ - K| - 2 * κ * |α + κ / 2|)]
    rw [sq_abs, mul_pow, mul_pow, sq_abs, hκ2] at h5
    linarith
  have e : (8 / 3 * (G₁ - K) ^ 2 / K + 11 * (α + κ / 2) ^ 2) * (3 * K / 4) =
      2 * (G₁ - K) ^ 2 + 33 / 4 * K * (α + κ / 2) ^ 2 := by
    field_simp
    ring
  refine hE2.trans ?_
  rw [div_le_iff₀ (by positivity), e]
  have : 8 * K * (α + κ / 2) ^ 2 ≤ 33 / 4 * K * (α + κ / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

theorem frame_error_le {G₀ G₁ G₀₁ K : ℝ} (hK : 0 < K)
    (h0 : |G₀ - K| ≤ K / 64) (h1 : |G₁ - K| ≤ K / 64) (h2 : |G₀₁ + K / 2| ≤ K / 64) :
    0 < G₀ ∧ 0 < G₁ - (G₀₁ / √G₀) ^ 2 ∧
      (√G₀ - √K) ^ 2 + (G₀₁ / √G₀ + √K / 2) ^ 2 + (√(G₁ - (G₀₁ / √G₀) ^ 2) - √3 * √K / 2) ^ 2 ≤
        200 / K * ((G₀ - K) ^ 2 + (G₁ - K) ^ 2 + (G₀₁ + K / 2) ^ 2) := by
  obtain ⟨h0l, h0u⟩ := abs_le.1 h0
  have hG0 : 0 < G₀ := by linarith
  have hκ0 : 0 < √K := Real.sqrt_pos.2 hK
  have hκ2 : √K ^ 2 = K := Real.sq_sqrt hK.le
  have ha2 : √G₀ ^ 2 = G₀ := Real.sq_sqrt hG0.le
  have ha0 : 0 < √G₀ := Real.sqrt_pos.2 hG0
  have hE0 : (√G₀ - √K) ^ 2 ≤ (G₀ - K) ^ 2 / K := sq_sqrt_sub_sqrt_le hG0.le hK
  have hE1 := frame_first_error_le (G₀₁ := G₀₁) hκ0 hκ2 ha0 (by rw [ha2]; linarith) hE0
  have a1 : (G₀₁ + K / 2) ^ 2 ≤ (K / 64) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have a2 : (G₀ - K) ^ 2 ≤ (K / 64) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsmall : 8 * (G₀₁ + K / 2) ^ 2 / K + 2 * (G₀ - K) ^ 2 / K ≤ K / 400 := by
    rw [show 8 * (G₀₁ + K / 2) ^ 2 / K + 2 * (G₀ - K) ^ 2 / K =
      (8 * (G₀₁ + K / 2) ^ 2 + 2 * (G₀ - K) ^ 2) / K by ring, div_le_iff₀ hK]
    nlinarith
  have hαabs : |G₀₁ / √G₀ + √K / 2| ≤ √K / 20 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow, hκ2]
    linarith
  obtain ⟨hβpos, hE2⟩ := frame_second_error_le hκ0 hκ2 hαabs h1
  refine ⟨hG0, hβpos, ?_⟩
  have e2 : (G₀ - K) ^ 2 / K + 12 * (8 * (G₀₁ + K / 2) ^ 2 / K + 2 * (G₀ - K) ^ 2 / K) +
      8 / 3 * (G₁ - K) ^ 2 / K = (25 * (G₀ - K) ^ 2 + 96 * (G₀₁ + K / 2) ^ 2 +
        8 / 3 * (G₁ - K) ^ 2) / K := by
    ring
  have e3 : 200 / K * ((G₀ - K) ^ 2 + (G₁ - K) ^ 2 + (G₀₁ + K / 2) ^ 2) =
      (200 * ((G₀ - K) ^ 2 + (G₁ - K) ^ 2 + (G₀₁ + K / 2) ^ 2)) / K := by
    ring
  have hsum : (√G₀ - √K) ^ 2 + (G₀₁ / √G₀ + √K / 2) ^ 2 +
      (√(G₁ - (G₀₁ / √G₀) ^ 2) - √3 * √K / 2) ^ 2 ≤
      (25 * (G₀ - K) ^ 2 + 96 * (G₀₁ + K / 2) ^ 2 + 8 / 3 * (G₁ - K) ^ 2) / K := by
    rw [← e2]
    linarith
  rw [e3]
  refine hsum.trans (div_le_div_of_nonneg_right ?_ hK.le)
  nlinarith [sq_nonneg (G₀ - K), sq_nonneg (G₁ - K), sq_nonneg (G₀₁ + K / 2)]
theorem three_point_side_identity (b₀ b₁ : EuclideanSpace ℝ (Fin n)) :
    ‖b₀ - b₁‖ ^ 2 + ‖b₁ - (-b₀ - b₁)‖ ^ 2 + ‖(-b₀ - b₁) - b₀‖ ^ 2 =
      3 * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖-b₀ - b₁‖ ^ 2) := by
  simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, real_inner_comm b₀ b₁]
  ring

theorem exists_frame_near_three {b₀ b₁ : EuclideanSpace ℝ (Fin n)} {K r : ℝ} (hK : 0 < K)
    (h0 : |‖b₀‖ ^ 2 - K| ≤ r) (h1 : |‖b₁‖ ^ 2 - K| ≤ r) (h2 : |⟪b₀, b₁⟫ + K / 2| ≤ r)
    (hr : r ≤ K / 64) :
    ∃ u v : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
      ‖b₀ - √K • propellerPoint u v ((0 : Fin 3) : ℕ)‖ ^ 2 +
        ‖b₁ - √K • propellerPoint u v ((1 : Fin 3) : ℕ)‖ ^ 2 +
        ‖(-b₀ - b₁) - √K • propellerPoint u v ((2 : Fin 3) : ℕ)‖ ^ 2 ≤ 1800 / K * r ^ 2 := by
  set G₀ := ‖b₀‖ ^ 2
  set G₁ := ‖b₁‖ ^ 2
  set G₀₁ := ⟪b₀, b₁⟫
  obtain ⟨hG0, hβ, herr⟩ := frame_error_le hK (h0.trans hr) (h1.trans hr) (h2.trans hr)
  set a := √G₀ with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 hG0
  have ha2 : a ^ 2 = G₀ := Real.sq_sqrt hG0.le
  set α := G₀₁ / a with hα
  set β := √(G₁ - α ^ 2) with hβdef
  have hβ0 : 0 < β := Real.sqrt_pos.2 hβ
  have hβ2 : β ^ 2 = G₁ - α ^ 2 := Real.sq_sqrt hβ.le
  set u := a⁻¹ • b₀ with hu_def
  set w := b₁ - (α / a) • b₀ with hw_def
  set v := β⁻¹ • w with hv_def
  have hb0 : b₀ = a • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul]
  have hnb0 : ‖b₀‖ = a := by
    rw [ha, ← Real.sqrt_sq (norm_nonneg b₀)]
  have hu : ‖u‖ = 1 := by
    rw [hu_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha0, hnb0,
      inv_mul_cancel₀ ha0.ne']
  have hw2 : ‖w‖ ^ 2 = β ^ 2 := by
    rw [hβ2, hw_def, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm b₁ b₀, hα]
    simp only [G₀, G₁, G₀₁] at ha2 ⊢
    rw [← ha2]
    field_simp
    rw [real_inner_comm b₀ b₁]
    ring
  have hnw : ‖w‖ = β := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hβ0.le]; exact hw2
  have hv : ‖v‖ = 1 := by
    rw [hv_def, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hβ0, hnw,
      inv_mul_cancel₀ hβ0.ne']
  have huw : ⟪u, w⟫ = 0 := by
    rw [hu_def, hw_def, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hα]
    simp only [G₀, G₀₁] at ha2 ⊢
    rw [← ha2]
    field_simp
    ring
  have huv : ⟪u, v⟫ = 0 := by rw [hv_def, real_inner_smul_right, huw, mul_zero]
  have hbv : β • v = w := by
    rw [hv_def, smul_smul, mul_inv_cancel₀ hβ0.ne', one_smul]
  have hau : α • u = (α / a) • b₀ := by
    rw [hu_def, smul_smul, div_eq_mul_inv]
  have hb1 : b₁ = α • u + β • v := by
    rw [hbv, hau, hw_def]
    abel
  refine ⟨u, v, hu, hv, huv, ?_⟩
  rw [propellerPoint_zero, propellerPoint_one, propellerPoint_two]
  have e0 : b₀ - √K • ((1 : ℝ) • u + (0 : ℝ) • v) = (a - √K) • u + (0 : ℝ) • v := by
    rw [hb0]; module
  have e1 : b₁ - √K • ((-1 / 2 : ℝ) • u + (√3 / 2) • v) =
      (α + √K / 2) • u + (β - √3 * √K / 2) • v := by
    rw [hb1]; module
  have e2 : (-b₀ - b₁) - √K • ((-1 / 2 : ℝ) • u + (-(√3 / 2)) • v) =
      (-(a - √K) - (α + √K / 2)) • u + (-(β - √3 * √K / 2)) • v := by
    rw [hb0, hb1]; module
  rw [e0, e1, e2, norm_sq_smul_add_smul hu hv huv, norm_sq_smul_add_smul hu hv huv,
    norm_sq_smul_add_smul hu hv huv]
  have hG : (G₀ - K) ^ 2 + (G₁ - K) ^ 2 + (G₀₁ + K / 2) ^ 2 ≤ 3 * r ^ 2 := by
    have a0 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have a1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have a2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs] at a0 a1 a2
    linarith
  have hfin := herr.trans (mul_le_mul_of_nonneg_left hG (by positivity))
  have e3 : 200 / K * (3 * r ^ 2) = 600 / K * r ^ 2 := by ring
  rw [e3] at hfin
  have hq : (-(a - √K) - (α + √K / 2)) ^ 2 ≤ 2 * (a - √K) ^ 2 + 2 * (α + √K / 2) ^ 2 := by
    nlinarith [sq_nonneg ((a - √K) - (α + √K / 2))]
  rw [neg_sq (β - √3 * √K / 2)]
  have h6 : 1800 / K * r ^ 2 = 3 * (600 / K * r ^ 2) := by ring
  rw [h6]
  have hX := sq_nonneg (a - √K)
  have hY := sq_nonneg (α + √K / 2)
  have hZ := sq_nonneg (β - √3 * √K / 2)
  nlinarith

end B0172

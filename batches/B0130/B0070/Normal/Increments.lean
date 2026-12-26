module

public import B0070.Normal.Quantile
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0070

open Real Set

theorem abs_normalCdf_sub_le (x y : ℝ) : |normalCdf x - normalCdf y| ≤ |x - y| / 2 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := normalCdf) (f' := phi)
    (C := 1 / 2) (s := univ) (fun t _ ↦ (hasDerivAt_normalCdf t).hasDerivWithinAt)
    (fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (phi_pos t)]
      exact (phi_le t).trans phi_zero_le_half)
    convex_univ (mem_univ y) (mem_univ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith

theorem hasDerivAt_normalCdf_affine (ρ b c θ : ℝ) :
    HasDerivAt (fun θ ↦ normalCdf ((ρ * θ - b) / c)) (ρ / c * phi ((ρ * θ - b) / c)) θ := by
  have h1 : HasDerivAt (fun θ ↦ (ρ * θ - b) / c) (ρ / c) θ := by
    simpa using (((hasDerivAt_id' θ).const_mul ρ).sub_const b).div_const c
  exact ((hasDerivAt_normalCdf ((ρ * θ - b) / c)).comp θ h1).congr_deriv (mul_comm _ _)

theorem monotone_normalCdf_affine {ρ b c : ℝ} (hρ : 0 ≤ ρ) (hc : 0 < c) :
    Monotone (fun θ ↦ normalCdf ((ρ * θ - b) / c)) := by
  intro θ θ' h
  refine strictMono_normalCdf.monotone ?_
  have : ρ * θ - b ≤ ρ * θ' - b := by nlinarith
  exact div_le_div_of_nonneg_right this hc.le

theorem abs_normalCdf_affine_sub_le {ρ b θ W : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hW : 1 ≤ W) :
    |normalCdf ((ρ * θ - b) / √(1 - ρ ^ 2)) - normalCdf ((ρ * b - b) / √(1 - ρ ^ 2))| ≤
      min |θ - b| W / √(1 - ρ) := by
  have h1 : 0 < 1 - ρ := by linarith
  have hs : 0 < √(1 - ρ) := Real.sqrt_pos.2 h1
  have hs1 : √(1 - ρ) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hc : √(1 - ρ) ≤ √(1 - ρ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hcpos : 0 < √(1 - ρ ^ 2) := hs.trans_le hc
  rcases le_total |θ - b| W with h | h
  · rw [min_eq_left h]
    have hd := abs_normalCdf_sub_le ((ρ * θ - b) / √(1 - ρ ^ 2)) ((ρ * b - b) / √(1 - ρ ^ 2))
    have e : (ρ * θ - b) / √(1 - ρ ^ 2) - (ρ * b - b) / √(1 - ρ ^ 2) =
        ρ * (θ - b) / √(1 - ρ ^ 2) := by ring
    rw [e, abs_div, abs_mul, abs_of_nonneg hρ0, abs_of_pos hcpos] at hd
    refine hd.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) hs]
    have h2 : ρ * √(1 - ρ) ≤ 1 * √(1 - ρ ^ 2) := mul_le_mul hρ1.le hc hs.le zero_le_one
    have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (θ - b))
    have h4 : 0 ≤ |θ - b| * √(1 - ρ ^ 2) := mul_nonneg (abs_nonneg _) hcpos.le
    nlinarith
  · rw [min_eq_right h, le_div_iff₀ hs]
    have a0 := normalCdf_nonneg ((ρ * θ - b) / √(1 - ρ ^ 2))
    have a1 := normalCdf_le_one ((ρ * θ - b) / √(1 - ρ ^ 2))
    have b0 := normalCdf_nonneg ((ρ * b - b) / √(1 - ρ ^ 2))
    have b1 := normalCdf_le_one ((ρ * b - b) / √(1 - ρ ^ 2))
    have hab : |normalCdf ((ρ * θ - b) / √(1 - ρ ^ 2)) -
        normalCdf ((ρ * b - b) / √(1 - ρ ^ 2))| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    have := mul_le_mul hab hs1 hs.le zero_le_one
    linarith

theorem affine_sq_sub_le {ρ b t : ℝ} (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hq : ρ * (1 + b) ^ 2 ≤ (2 ^ 12)⁻¹) (ht1 : t ≤ 9 * (1 + b)) (ht2 : -(8 * (1 + b)) ≤ t) :
    (ρ * t - b) ^ 2 - b ^ 2 * (1 - ρ ^ 2) ≤ 1 / 128 := by
  have hs1 : 1 ≤ (1 + b) ^ 2 := by nlinarith
  have hρ12 : ρ ≤ (2 ^ 12)⁻¹ := by
    have := mul_le_mul_of_nonneg_left hs1 hρ.le
    linarith
  have e : (ρ * t - b) ^ 2 - b ^ 2 * (1 - ρ ^ 2) =
      ρ ^ 2 * t ^ 2 + 2 * ρ * b * (-t) + ρ ^ 2 * b ^ 2 := by ring
  rw [e]
  have htt : t ^ 2 ≤ 81 * (1 + b) ^ 2 := by nlinarith
  have hn1 : ρ ^ 2 * t ^ 2 ≤ 81 * (ρ * (ρ * (1 + b) ^ 2)) := by
    have := mul_le_mul_of_nonneg_left htt (sq_nonneg ρ)
    linarith
  have hn1' : ρ * (ρ * (1 + b) ^ 2) ≤ (2 ^ 12)⁻¹ * (2 ^ 12)⁻¹ :=
    mul_le_mul hρ12 hq (by positivity) (by positivity)
  have hn2 : 2 * ρ * b * (-t) ≤ 16 * (ρ * (1 + b) ^ 2) := by
    have h1 : 2 * ρ * b * (-t) ≤ 2 * ρ * b * (8 * (1 + b)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : b * (1 + b) ≤ (1 + b) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * ρ)
    linarith
  have hn3 : ρ ^ 2 * b ^ 2 ≤ ρ * (ρ * (1 + b) ^ 2) := by
    have : b ^ 2 ≤ (1 + b) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (sq_nonneg ρ)
    linarith
  norm_num at hn1' hq ⊢
  linarith

theorem phi_affine_ge {ρ b t : ℝ} (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hρs : ρ ≤ (2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) (ht : t ∈ Icc (b - 8 * (1 + b)) (b + 8 * (1 + b))) :
    127 / 128 * ρ * phi b ≤ ρ / √(1 - ρ ^ 2) * phi ((ρ * t - b) / √(1 - ρ ^ 2)) := by
  have hs2 : 0 < (1 + b) ^ 2 := by positivity
  have hq : ρ * (1 + b) ^ 2 ≤ (2 ^ 12)⁻¹ := by
    have := mul_le_mul_of_nonneg_right hρs hs2.le
    rwa [mul_assoc, inv_mul_cancel₀ hs2.ne', mul_one] at this
  have hρ1 : ρ < 1 := by
    have : 1 ≤ (1 + b) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this hρ.le
    norm_num at hq
    linarith
  have hA := affine_sq_sub_le (t := t) hb hρ hq (by linarith [ht.2]) (by linarith [ht.1])
  have hc2 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcpos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hc1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hρ2 : ρ ^ 2 ≤ 1 / 2 := by nlinarith
  set c := √(1 - ρ ^ 2)
  set y := (ρ * t - b) / c
  have hcc : 0 < c ^ 2 := by positivity
  have hy : y ^ 2 - b ^ 2 ≤ 1 / 64 := by
    have e : y ^ 2 - b ^ 2 = ((ρ * t - b) ^ 2 - b ^ 2 * c ^ 2) / c ^ 2 := by
      simp only [y]
      field_simp
    rw [e, div_le_iff₀ hcc, hc2]
    linarith
  have he : 127 / 128 ≤ exp ((b ^ 2 - y ^ 2) / 2) := by
    have := add_one_le_exp ((b ^ 2 - y ^ 2) / 2)
    linarith
  have hφ : 127 / 128 * phi b ≤ phi y := by
    rw [phi_eq_mul_exp b y]
    have := mul_le_mul_of_nonneg_left he (phi_pos b).le
    linarith
  have hρc : ρ ≤ ρ / c := by
    rw [le_div_iff₀ hcpos]
    have := mul_le_mul_of_nonneg_left hc1 hρ.le
    linarith
  calc 127 / 128 * ρ * phi b = ρ * (127 / 128 * phi b) := by ring
    _ ≤ ρ / c * phi y := mul_le_mul hρc hφ (mul_nonneg (by norm_num) (phi_pos b).le)
        (div_nonneg hρ.le hcpos.le)

theorem normalCdf_affine_sub_ge {ρ b θ : ℝ} (hb : 0 ≤ b) (hρ : 0 < ρ)
    (hρs : ρ ≤ (2 ^ 12)⁻¹ * ((1 + b) ^ 2)⁻¹) :
    127 / 128 * ρ * phi b * min |θ - b| (8 * (1 + b)) ≤
      |normalCdf ((ρ * θ - b) / √(1 - ρ ^ 2)) - normalCdf ((ρ * b - b) / √(1 - ρ ^ 2))| := by
  have hρ1 : ρ < 1 := by
    have : (2 ^ 12 : ℝ)⁻¹ * ((1 + b) ^ 2)⁻¹ ≤ (2 ^ 12)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (by nlinarith)) (by positivity)
    linarith
  have hcpos : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set c := √(1 - ρ ^ 2)
  set L : ℝ → ℝ := fun θ ↦ normalCdf ((ρ * θ - b) / c) with hL
  set W := 8 * (1 + b)
  set k := 127 / 128 * ρ * phi b
  have hW : 0 < W := by simp only [W]; linarith
  have hk : 0 ≤ k := by simp only [k]; have := phi_pos b; positivity
  have hmono : Monotone L := monotone_normalCdf_affine hρ.le hcpos
  have hD : ∀ x ∈ Icc (b - W) (b + W), ∀ y ∈ Icc (b - W) (b + W), x ≤ y →
      k * (y - x) ≤ L y - L x := by
    refine (convex_Icc _ _).mul_sub_le_image_sub_of_le_deriv ?_ ?_ ?_
    · exact (continuous_normalCdf.comp (by fun_prop)).continuousOn
    · exact fun t _ ↦ (hasDerivAt_normalCdf_affine ρ b c t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_normalCdf_affine ρ b c t).deriv]
      exact phi_affine_ge hb hρ hρs (Ioo_subset_Icc_self ht)
  have hbD : b ∈ Icc (b - W) (b + W) := ⟨by linarith, by linarith⟩
  show k * min |θ - b| W ≤ |L θ - L b|
  rcases le_total b θ with h1 | h1
  · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (hmono h1))]
    rcases le_total θ (b + W) with h2 | h2
    · have := hD b hbD θ ⟨by linarith, h2⟩ h1
      have : min (θ - b) W ≤ θ - b := min_le_left _ _
      nlinarith
    · have h3 := hD b hbD (b + W) ⟨by linarith, le_rfl⟩ (by linarith)
      have h4 := hmono h2
      have : min (θ - b) W ≤ W := min_le_right _ _
      have : k * min (θ - b) W ≤ k * W := mul_le_mul_of_nonneg_left this hk
      nlinarith
  · rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 (hmono h1))]
    rcases le_total (b - W) θ with h2 | h2
    · have := hD θ ⟨h2, by linarith⟩ b hbD h1
      have : min (-(θ - b)) W ≤ -(θ - b) := min_le_left _ _
      nlinarith
    · have h3 := hD (b - W) ⟨le_rfl, by linarith⟩ b hbD (by linarith)
      have h4 := hmono h2
      have : min (-(θ - b)) W ≤ W := min_le_right _ _
      have : k * min (-(θ - b)) W ≤ k * W := mul_le_mul_of_nonneg_left this hk
      nlinarith

theorem exp_three_le : exp 3 ≤ 21 := by
  have h : exp (3 : ℝ) = exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  have := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have : exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ h0.le this.le 3
  norm_num at this
  linarith

theorem affine_sq_sub_le_of_mul_eq {σ b t : ℝ} (hb : 0 ≤ b) (hσ0 : 0 ≤ σ)
    (hσs : σ * (4 * (1 + b) ^ 2) = 1) (ht1 : t ≤ 9 * (1 + b)) :
    b ^ 2 * (1 - σ ^ 2) - (σ * t - b) ^ 2 ≤ 9 / 2 := by
  have e : b ^ 2 * (1 - σ ^ 2) - (σ * t - b) ^ 2 =
      2 * σ * (t * b) - (σ * t) ^ 2 - (σ * b) ^ 2 := by ring
  rw [e]
  have h1 : t * b ≤ 9 * (1 + b) * (1 + b) := by
    rcases le_total 0 t with h | h
    · exact mul_le_mul ht1 (by linarith) hb (by positivity)
    · nlinarith
  have h2 : 2 * σ * (t * b) ≤ 2 * σ * (9 * (1 + b) * (1 + b)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * σ * (9 * (1 + b) * (1 + b)) = 9 / 2 := by
    calc 2 * σ * (9 * (1 + b) * (1 + b)) = 9 / 2 * (σ * (4 * (1 + b) ^ 2)) := by ring
      _ = 9 / 2 := by rw [hσs, mul_one]
  nlinarith [sq_nonneg (σ * t), sq_nonneg (σ * b)]

theorem phi_affine_le {b t : ℝ} (hb : 0 ≤ b)
    (ht : t ∈ Icc (b - 8 * (1 + b)) (b + 8 * (1 + b))) :
    (4 * (1 + b) ^ 2)⁻¹ / √(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2) *
        phi (((4 * (1 + b) ^ 2)⁻¹ * t - b) / √(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2)) ≤
      42 * (4 * (1 + b) ^ 2)⁻¹ * phi b := by
  have hσs : (4 * (1 + b) ^ 2)⁻¹ * (4 * (1 + b) ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
  have hσ0 : 0 < (4 * (1 + b) ^ 2)⁻¹ := by positivity
  have hB := affine_sq_sub_le_of_mul_eq (t := t) hb hσ0.le hσs (by linarith [ht.2])
  have hσ4 : (4 * (1 + b) ^ 2)⁻¹ ≤ 1 / 4 := by
    have h4 : (4 : ℝ) ≤ 4 * (1 + b) ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 hσ0.le
    linarith
  set σ := (4 * (1 + b) ^ 2)⁻¹
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by nlinarith
  have hc2 : √(1 - σ ^ 2) ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcpos : 0 < √(1 - σ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  set c := √(1 - σ ^ 2)
  have hch : 15 / 16 ≤ c ^ 2 := by rw [hc2]; linarith
  have hc12 : 1 / 2 ≤ c := by nlinarith
  set y := (σ * t - b) / c
  have hcc : 0 < c ^ 2 := by positivity
  have hy : (b ^ 2 - y ^ 2) / 2 ≤ 3 := by
    have e : b ^ 2 - y ^ 2 = (b ^ 2 * c ^ 2 - (σ * t - b) ^ 2) / c ^ 2 := by
      simp only [y]
      field_simp
    rw [e, div_div, div_le_iff₀ (by positivity)]
    rw [hc2] at hch ⊢
    nlinarith
  have hφ : phi y ≤ 21 * phi b := by
    rw [phi_eq_mul_exp b y]
    have := (exp_le_exp.2 hy).trans exp_three_le
    have := mul_le_mul_of_nonneg_left this (phi_pos b).le
    linarith
  have hσc : σ / c ≤ 2 * σ := by
    rw [div_le_iff₀ hcpos]
    have := mul_le_mul_of_nonneg_left hc12 hσ0.le
    linarith
  calc σ / c * phi y ≤ 2 * σ * (21 * phi b) :=
        mul_le_mul hσc hφ (phi_nonneg _) (by positivity)
    _ = 42 * σ * phi b := by ring

theorem abs_normalCdf_affine_sub_le_mul {b θ : ℝ} (hb : 0 ≤ b) (hθ : |θ - b| ≤ 8 * (1 + b)) :
    |normalCdf (((4 * (1 + b) ^ 2)⁻¹ * θ - b) / √(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2)) -
        normalCdf (((4 * (1 + b) ^ 2)⁻¹ * b - b) / √(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2))| ≤
      42 * (4 * (1 + b) ^ 2)⁻¹ * phi b * |θ - b| := by
  have hθD : θ ∈ Icc (b - 8 * (1 + b)) (b + 8 * (1 + b)) := by
    rw [abs_le] at hθ
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hbD : b ∈ Icc (b - 8 * (1 + b)) (b + 8 * (1 + b)) := ⟨by linarith, by linarith⟩
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ ↦ normalCdf (((4 * (1 + b) ^ 2)⁻¹ * θ - b) / √(1 - (4 * (1 + b) ^ 2)⁻¹ ^ 2)))
    (C := 42 * (4 * (1 + b) ^ 2)⁻¹ * phi b)
    (fun t _ ↦ (hasDerivAt_normalCdf_affine _ b _ t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (div_nonneg (by positivity)
        (Real.sqrt_nonneg _)) (phi_nonneg _))]
      exact phi_affine_le hb ht)
    (convex_Icc _ _) hbD hθD
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

theorem normalCdf_affine_eq {σ b : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    2 * normalCdf ((σ * b - b) / √(1 - σ ^ 2)) =
      2 * normalCdf (√(1 - σ ^ 2) / (1 + σ) * normalQuantile (1 - normalCdf b)) := by
  rw [← normalCdf_neg, normalQuantile_normalCdf]
  have hc2 : √(1 - σ ^ 2) ^ 2 = 1 - σ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hcpos : 0 < √(1 - σ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h1 : √(1 - σ ^ 2) / (1 + σ) = (1 - σ) / √(1 - σ ^ 2) := by
    rw [div_eq_div_iff (by linarith) hcpos.ne']
    linear_combination hc2
  rw [h1]
  congr 2
  ring

end B0070

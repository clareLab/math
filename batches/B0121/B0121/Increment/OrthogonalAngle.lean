module

public import B0121.Increment.AngleIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

namespace B0121

open Real Set

noncomputable def orthogonalAngleValue (d : ℕ) (q s : ℝ) : ℝ :=
  s * (sin (arctan (s / q)) ^ d / d) - q * sinPowIntegral d (arctan (s / q))

theorem orthogonalAngleValue_zero (d : ℕ) (q : ℝ) : orthogonalAngleValue d q 0 = 0 := by
  simp [orthogonalAngleValue, sinPowIntegral_zero]

theorem sin_arctan_div (s q : ℝ) :
    sin (arctan (s / q)) = s / q * cos (arctan (s / q)) := by
  rw [sin_arctan, cos_arctan]
  ring

theorem hasDerivAt_orthogonalAngleValue (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q) (s : ℝ) :
    HasDerivAt (orthogonalAngleValue d q) ((s / q * cos (arctan (s / q))) ^ d / d) s := by
  have hθ : HasDerivAt (fun s ↦ arctan (s / q)) (1 / (1 + (s / q) ^ 2) * (1 / q)) s :=
    ((hasDerivAt_id' s).div_const q).arctan
  have h1 := ((hasDerivAt_id' s).mul ((hθ.sin.pow d).div_const (d : ℝ))).sub
    (((hasDerivAt_sinPowIntegral d (arctan (s / q))).comp s hθ).const_mul q)
  refine h1.congr_deriv ?_
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Pi.pow_apply, Nat.add_sub_cancel]
  rw [sin_arctan_div s q]
  push_cast
  have hqi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have hm : ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (s ^ (m + 1) * q⁻¹ ^ (m + 1) * cos (arctan (s / q)) ^ (m + 1) *
    (1 / (1 + (s / q) ^ 2))) * (hm - hqi)

theorem integral_max_cos_sub_sin (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q) {s : ℝ}
    (hs : 0 ≤ s) :
    ∫ t in (0 : ℝ)..π, max (s * cos t + (0 - q) * sin t) 0 * sin t ^ (d - 1) =
      orthogonalAngleValue d q s := by
  set θ := arctan (s / q)
  have hc : 0 < cos θ := cos_arctan_pos _
  have hsθ : sin θ = s / q * cos θ := sin_arctan_div s q
  have hθ0 : 0 ≤ θ := by
    have := arctan_strictMono.monotone (div_nonneg hs hq.le)
    rwa [arctan_zero] at this
  have hθ1 : θ < π / 2 := arctan_lt_pi_div_two _
  have key : ∀ t, s * cos t + (0 - q) * sin t = q / cos θ * sin (θ - t) := by
    intro t
    have hc' := hc.ne'
    have hq' := hq.ne'
    rw [sin_sub, hsθ]
    field_simp
    ring
  rw [integral_max_of_sign d hd hθ0 (by linarith [pi_pos]) (fun t ht ↦ ?_) (fun t ht ↦ ?_)]
  · show _ = s * (sin θ ^ d / d) - q * sinPowIntegral d θ
    ring
  · rw [key]
    exact mul_nonneg (div_nonneg hq.le hc.le)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2]) (by linarith [ht.1, pi_pos]))
  · rw [key]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hq.le hc.le)
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.1]) (by linarith [ht.2]))

theorem orthogonalAngleValue_le (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q) {s : ℝ}
    (hs : 0 ≤ s) :
    orthogonalAngleValue d q s ≤ s ^ (d + 1) / ((d : ℝ) + 1) * ((1 / q) ^ d / d) := by
  have hder : ∀ x, HasDerivAt (fun x ↦ x ^ (d + 1) / ((d : ℝ) + 1) * ((1 / q) ^ d / d) -
      orthogonalAngleValue d q x) (((d + 1 : ℕ) : ℝ) * x ^ d / ((d : ℝ) + 1) * ((1 / q) ^ d / d) -
        (x / q * cos (arctan (x / q))) ^ d / d) x := by
    intro x
    have h1 := ((hasDerivAt_pow (d + 1) x).div_const ((d : ℝ) + 1)).mul_const ((1 / q) ^ d / d)
    simp only [Nat.add_sub_cancel] at h1
    exact h1.sub (hasDerivAt_orthogonalAngleValue d hd hq x)
  have hmono := monotoneOn_of_hasDerivAt_nonneg (a := 0) (b := s) hder fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hc0 : 0 ≤ cos (arctan (x / q)) := (cos_arctan_pos _).le
    have hc1 : cos (arctan (x / q)) ≤ 1 := cos_le_one _
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have e : ((d + 1 : ℕ) : ℝ) * x ^ d / ((d : ℝ) + 1) * ((1 / q) ^ d / d) = (x / q) ^ d / d := by
      have hq' := hq.ne'
      have hd' := hd0.ne'
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      simp only [div_pow, one_pow]
      field_simp
    rw [e, mul_pow, sub_nonneg]
    have h2 : (x / q) ^ d * cos (arctan (x / q)) ^ d ≤ (x / q) ^ d :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hc0 hc1)
    exact (div_le_div_iff_of_pos_right hd0).2 h2
  have h := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hz : (0 : ℝ) ^ (d + 1) = 0 := zero_pow (by omega)
  simp only [orthogonalAngleValue_zero, hz, zero_div, zero_mul, sub_zero] at h
  linarith

theorem le_orthogonalAngleValue (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q) {s : ℝ}
    (hs : 0 ≤ s) :
    cos (arctan (s / q)) ^ d * (s ^ (d + 1) / ((d : ℝ) + 1) * ((1 / q) ^ d / d)) ≤
      orthogonalAngleValue d q s := by
  set c := cos (arctan (s / q))
  have hder : ∀ x, HasDerivAt (fun x ↦ orthogonalAngleValue d q x -
      c ^ d * (x ^ (d + 1) / ((d : ℝ) + 1) * ((1 / q) ^ d / d)))
      ((x / q * cos (arctan (x / q))) ^ d / d -
        c ^ d * (((d + 1 : ℕ) : ℝ) * x ^ d / ((d : ℝ) + 1) * ((1 / q) ^ d / d))) x := by
    intro x
    have h1 := ((hasDerivAt_pow (d + 1) x).div_const ((d : ℝ) + 1)).mul_const ((1 / q) ^ d / d)
    simp only [Nat.add_sub_cancel] at h1
    exact (hasDerivAt_orthogonalAngleValue d hd hq x).sub (h1.const_mul (c ^ d))
  have hmono := monotoneOn_of_hasDerivAt_nonneg (a := 0) (b := s) hder fun x hx ↦ by
    have hx0 : 0 < x := hx.1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hθ : arctan (x / q) ≤ arctan (s / q) :=
      arctan_strictMono.monotone (div_le_div_of_nonneg_right hx.2.le hq.le)
    have hθ0 : 0 ≤ arctan (x / q) := by
      have := arctan_strictMono.monotone (div_nonneg hx0.le hq.le)
      rwa [arctan_zero] at this
    have hcx : c ≤ cos (arctan (x / q)) :=
      cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [arctan_lt_pi_div_two (s / q), pi_pos]) hθ
    have hc0 : 0 ≤ c := (cos_arctan_pos _).le
    have e : ((d + 1 : ℕ) : ℝ) * x ^ d / ((d : ℝ) + 1) * ((1 / q) ^ d / d) = (x / q) ^ d / d := by
      have hq' := hq.ne'
      have hd' := hd0.ne'
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      simp only [div_pow, one_pow]
      field_simp
    rw [e, mul_pow, sub_nonneg]
    have h2 : (x / q) ^ d * c ^ d ≤ (x / q) ^ d * cos (arctan (x / q)) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hcx d) (by positivity)
    calc c ^ d * ((x / q) ^ d / d) = (x / q) ^ d * c ^ d / d := by ring
      _ ≤ _ := (div_le_div_iff_of_pos_right hd0).2 h2
  have h := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  have hz : (0 : ℝ) ^ (d + 1) = 0 := zero_pow (by omega)
  simp only [orthogonalAngleValue_zero, hz, zero_div, zero_mul, mul_zero, sub_zero] at h
  linarith

end B0121

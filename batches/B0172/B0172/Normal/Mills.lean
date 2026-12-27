module

public import B0172.Normal.Basic

@[expose] public section

namespace B0172

open MeasureTheory Real Set Filter Topology

theorem one_sub_normalCdf_pos (x : ℝ) : 0 < 1 - normalCdf x := by
  linarith [normalCdf_lt_one x]

theorem tendsto_one_sub_normalCdf_atTop : Tendsto (fun t ↦ 1 - normalCdf t) atTop (𝓝 0) := by
  have h := tendsto_normalCdf_atTop.const_sub (1 : ℝ)
  simpa using h

theorem hasDerivAt_one_sub_normalCdf_sub (x : ℝ) :
    HasDerivAt (fun x ↦ (1 - normalCdf x) - x * phi x / (1 + x ^ 2))
      (-(2 * phi x / (1 + x ^ 2) ^ 2)) x := by
  have h1 := ((hasDerivAt_id' x).mul (hasDerivAt_phi x)).div
    ((hasDerivAt_pow 2 x).const_add 1) (by positivity : (1 + x ^ 2) ≠ 0)
  have h2 := ((hasDerivAt_normalCdf x).const_sub 1).sub h1
  convert h2 using 1
  simp only [Pi.mul_apply]
  push_cast
  field_simp
  ring

theorem mul_phi_div_le (t : ℝ) : t * phi t / (1 + t ^ 2) ≤ 1 - normalCdf t := by
  rcases le_or_gt t 0 with ht | ht
  · have : t * phi t / (1 + t ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht (phi_nonneg t))
        (by positivity)
    linarith [normalCdf_le_one t]
  · have hq : Tendsto (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
    have hl : Tendsto (fun x ↦ (1 - normalCdf x) - x * phi x / (1 + x ^ 2)) atTop (𝓝 0) := by
      have := tendsto_one_sub_normalCdf_atTop.sub (tendsto_mul_phi_atTop.mul hq)
      simpa [div_eq_mul_inv] using this
    have h := nonneg_of_hasDerivAt_nonpos (a := 0)
      (fun x _ ↦ hasDerivAt_one_sub_normalCdf_sub x)
      (fun x _ ↦ by
        have : 0 < 2 * phi x / (1 + x ^ 2) ^ 2 := by
          have := phi_pos x
          positivity
        linarith) hl t ht.le
    linarith

theorem hasDerivAt_truncatedVariance (x : ℝ) :
    HasDerivAt (fun x ↦ (1 - normalCdf x) ^ 2 - phi x ^ 2 + x * phi x * (1 - normalCdf x))
      (phi x * (x * phi x - (1 + x ^ 2) * (1 - normalCdf x))) x := by
  have hb := (hasDerivAt_normalCdf x).const_sub 1
  have h := ((hb.pow 2).sub ((hasDerivAt_phi x).pow 2)).add
    (((hasDerivAt_id' x).mul (hasDerivAt_phi x)).mul hb)
  convert h using 1
  simp only [Pi.mul_apply]
  push_cast
  ring

theorem phi_mul_le_sq (t : ℝ) :
    phi t * (phi t - t * (1 - normalCdf t)) ≤ (1 - normalCdf t) ^ 2 := by
  have hl : Tendsto (fun x ↦ (1 - normalCdf x) ^ 2 - phi x ^ 2 + x * phi x * (1 - normalCdf x))
      atTop (𝓝 0) := by
    have h := ((tendsto_one_sub_normalCdf_atTop.pow 2).sub (tendsto_phi_atTop.pow 2)).add
      (tendsto_mul_phi_atTop.mul tendsto_one_sub_normalCdf_atTop)
    simpa using h
  have h := nonneg_of_hasDerivAt_nonpos (a := t) (fun x _ ↦ hasDerivAt_truncatedVariance x)
    (fun x _ ↦ by
      have h1 := mul_phi_div_le x
      rw [div_le_iff₀ (by positivity)] at h1
      exact mul_nonpos_of_nonneg_of_nonpos (phi_nonneg x) (by linarith)) hl t le_rfl
  nlinarith [h]

theorem antitone_hazard_sub : Antitone (fun x ↦ phi x / (1 - normalCdf x) - x) := by
  refine antitone_of_hasDerivAt_nonpos (f' := fun x ↦
    (-(x * phi x) * (1 - normalCdf x) - phi x * -phi x) / (1 - normalCdf x) ^ 2 - 1)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · exact ((hasDerivAt_phi x).div ((hasDerivAt_normalCdf x).const_sub 1)
      (one_sub_normalCdf_pos x).ne').sub (hasDerivAt_id' x)
  · have hpos := one_sub_normalCdf_pos x
    have h := phi_mul_le_sq x
    show (-(x * phi x) * (1 - normalCdf x) - phi x * -phi x) / (1 - normalCdf x) ^ 2 - 1 ≤ 0
    rw [sub_nonpos, div_le_one (pow_pos hpos 2)]
    nlinarith [h]

theorem hasDerivAt_log_one_sub_normalCdf_add (t₀ c x : ℝ) :
    HasDerivAt (fun x ↦ log (1 - normalCdf x) + c * (x - t₀) + (x - t₀) ^ 2 / 2)
      (-(phi x / (1 - normalCdf x)) + c + (x - t₀)) x := by
  have hb := (hasDerivAt_normalCdf x).const_sub 1
  have h := ((hb.log (one_sub_normalCdf_pos x).ne').add
    (((hasDerivAt_id' x).sub_const t₀).const_mul c)).add
    ((((hasDerivAt_id' x).sub_const t₀).pow 2).div_const 2)
  convert h using 1
  push_cast
  ring

theorem mul_exp_le_one_sub_normalCdf (t t₀ : ℝ) :
    (1 - normalCdf t₀) *
        exp (-(phi t₀ / (1 - normalCdf t₀)) * (t - t₀) - (t - t₀) ^ 2 / 2) ≤
      1 - normalCdf t := by
  set c := phi t₀ / (1 - normalCdf t₀) with hc
  set G : ℝ → ℝ := fun x ↦ log (1 - normalCdf x) + c * (x - t₀) + (x - t₀) ^ 2 / 2 with hG
  have hd : ∀ x, HasDerivAt G (-(phi x / (1 - normalCdf x)) + c + (x - t₀)) x :=
    fun x ↦ hasDerivAt_log_one_sub_normalCdf_add t₀ c x
  have hm := antitone_hazard_sub
  have key : G t₀ ≤ G t := by
    rcases lt_trichotomy t t₀ with h | h | h
    · obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope G _ h
        (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ hd y)
      have h1 : phi t₀ / (1 - normalCdf t₀) - t₀ ≤ phi x / (1 - normalCdf x) - x :=
        hm hx.2.le
      have h2 : -(phi x / (1 - normalCdf x)) + c + (x - t₀) ≤ 0 := by
        rw [hc]
        linarith
      rw [eq_div_iff (by linarith)] at hx'
      have := mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.2 h.le)
      linarith
    · rw [h]
    · obtain ⟨x, hx, hx'⟩ := exists_hasDerivAt_eq_slope G _ h
        (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ hd y)
      have h1 : phi x / (1 - normalCdf x) - x ≤ phi t₀ / (1 - normalCdf t₀) - t₀ :=
        hm hx.1.le
      have h2 : 0 ≤ -(phi x / (1 - normalCdf x)) + c + (x - t₀) := by
        rw [hc]
        linarith
      rw [eq_div_iff (by linarith)] at hx'
      have := mul_nonneg h2 (sub_nonneg.2 h.le)
      linarith
  have e1 : G t₀ = log (1 - normalCdf t₀) := by simp [hG]
  have e2 : G t = log (1 - normalCdf t) + c * (t - t₀) + (t - t₀) ^ 2 / 2 := rfl
  have h3 : log (1 - normalCdf t₀) + (-c * (t - t₀) - (t - t₀) ^ 2 / 2) ≤
      log (1 - normalCdf t) := by linarith
  have h4 := exp_le_exp.2 h3
  rwa [exp_add, exp_log (one_sub_normalCdf_pos t₀), exp_log (one_sub_normalCdf_pos t)] at h4

end B0172

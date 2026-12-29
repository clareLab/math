module

public import B0184.Length.Uniform

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem ceil_exp (x : ℝ) (hx : 0 ≤ x) :
    0 < ⌈exp x⌉₊ ∧ x ≤ log (⌈exp x⌉₊ : ℝ) ∧ log (⌈exp x⌉₊ : ℝ) ≤ x + 1 := by
  have he := Real.exp_pos x
  have hl := Nat.le_ceil (exp x)
  have hn := he.trans_le hl
  have hu := Nat.ceil_lt_add_one he.le
  refine ⟨Nat.ceil_pos.mpr he, (Real.le_log_iff_exp_le hn).mpr hl, ?_⟩
  have h := Real.log_le_log hn
    (show (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x by linarith [Real.one_le_exp_iff.mpr hx])
  rw [Real.log_mul (by norm_num) he.ne', Real.log_exp] at h
  linarith [Real.log_two_lt_d9]

theorem limit_bounds (h : ScaleAtLeastSixtyFour ε) :
    logScale ε - 49 * √(logScale ε) ≤ erasureDeficitLimit ε / ε ∧
    erasureDeficitLimit ε / ε ≤ logScale ε + 1 := by
  have he := h.1
  have h1 := h.2.1
  have hl := h.2.2
  obtain ⟨hn, hu, _⟩ := ceil_exp (logScale ε) (by linarith)
  have hb := (abs_le.mp (uniform_bound h hn)).1
  rw [lengthProfile, min_eq_left hu] at hb
  have hc : erasureDeficit ε ⌈exp (logScale ε)⌉₊ ≤ erasureDeficitLimit ε :=
    sub_le_sub_left (Tinf_le_rate (erasure ε) hn) _
  constructor
  · linarith [div_le_div_of_nonneg_right hc he.le]
  · have hi := M_le_E_add_Tinf (isLaw_erasure he.le h1.le)
    rw [div_le_iff₀' he, erasureDeficitLimit, deficitLimit]
    linarith [E_le_binary he h1]

variable {θ : ℝ}

theorem least_length (ht : 0 < θ) (ht' : θ < 1) (he : 0 < ε) (h1 : ε < 1) :
    IsLeast {m : ℕ | Retains ε θ m} (leastLength ε θ) := by
  have hne : {m : ℕ | Retains ε θ m}.Nonempty := by
    by_cases h : 0 < erasureDeficitLimit ε
    · by_contra hn
      have hh : erasureDeficitLimit ε ≤ θ * erasureDeficitLimit ε := by
        apply (isLUB_deficitRate (P := erasure ε)).2
        rintro _ ⟨n, rfl⟩
        exact le_of_not_gt (fun e => hn ⟨n + 1, n.succ_pos, e.le⟩)
      nlinarith
    · exact ⟨1, one_pos, (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp h)).trans
        (deficit_nonneg he h1)⟩
  exact ⟨Nat.sInf_mem hne, fun _ e => Nat.sInf_le e⟩

theorem least_bound (ht : 0 < θ) (ht' : θ < 1) (h : ScaleAtLeastSixtyFour ε)
    (htL : 50 ≤ (1 - θ) * √(logScale ε)) :
    |log (leastLength ε θ : ℝ) - θ * logScale ε| ≤ 98 * √(logScale ε) := by
  have he := h.1
  have hl : 0 < logScale ε := by linarith [h.2.2]
  have hs := (scale_sqrt h).1
  have hm := least_length ht ht' he h.2.1
  have hret : Retains ε θ (leastLength ε θ) := hm.1
  have hp := hret.1
  have hv := div_le_div_of_nonneg_right hret.2 he.le
  rw [mul_div_assoc] at hv
  obtain ⟨hlo, hup⟩ := limit_bounds h
  have hu := (abs_le.mp (uniform_bound h hp)).2
  unfold lengthProfile at hu
  rw [abs_le]
  constructor
  · have hh := min_le_right (logScale ε) (log (leastLength ε θ : ℝ))
    linarith only [hu, hh, hv, mul_le_mul_of_nonneg_left hlo ht.le, hs,
      mul_le_mul_of_nonneg_right ht'.le (Real.sqrt_nonneg (logScale ε))]
  · let x := θ * logScale ε + 50 * √(logScale ε)
    have hx : x ≤ logScale ε := by
      unfold x
      have hh := mul_le_mul_of_nonneg_right htL (Real.sqrt_nonneg (logScale ε))
      rw [mul_assoc (1 - θ), ← sq, Real.sq_sqrt hl.le] at hh
      linarith
    obtain ⟨hn, hn1, hn2⟩ := ceil_exp x (by unfold x; positivity)
    have hh := (abs_le.mp (uniform_bound h hn)).1
    have hh' : x ≤ lengthProfile ε ⌈exp x⌉₊ := le_min hx hn1
    have hn' : Retains ε θ ⌈exp x⌉₊ := by
      refine ⟨hn, ?_⟩
      rw [← div_le_div_iff_of_pos_right he, mul_div_assoc]
      unfold x at hh'
      linarith only [hh, hh', mul_le_mul_of_nonneg_left hup ht.le, hs, ht']
    have hh'' := Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hm.2 hn'))
    unfold x at hn2
    linarith

end Length

end B0184

module

public import B0184.Alphabet.Optimal

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Filter Topology

namespace Alphabet

variable {j k : ℕ} {ε : ℝ}

theorem scale_eventually (x : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, OddsAtLeastSixteen ε ∧ x < logScale ε := by
  filter_upwards [Ioo_mem_nhdsGT (exp_pos (-x)),
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 33)] with ε hx h
  have he := h.1
  refine ⟨⟨he, by linarith [h.2], ?_⟩, ?_⟩
  · rw [odds, le_div_iff₀ (by positivity)]
    linarith [h.2]
  · rw [logScale, one_div, Real.log_inv, lt_neg]
    exact (Real.log_lt_iff_lt_exp he).mpr hx.2

theorem finite_cap_upper (h : OddsAtLeastSixteen ε) (hj : AdmissibleCap j)
    (hk : AdmissibleCap k) {n : ℕ} (hn : j = n ∧ 2 ≤ j ∨ k = n ∧ 2 ≤ k) :
    cappedDeficit ε j k / ε ≤ 9 + log n := by
  rw [div_le_iff₀ h.1]
  apply csSup_le (values_nonempty h.1 h.2.1 hj hk)
  rintro _ ⟨r, hc, hd, rfl⟩
  have hu : min r.cardC r.cardD ≤ n := by
    rcases hn with ⟨rfl, hj'⟩ | ⟨rfl, hk'⟩
    · exact min_le_of_left_le (hc.resolve_left (by omega))
    · exact min_le_of_right_le (hd.resolve_left (by omega))
  obtain ⟨i, hi⟩ := exists_pos_of_isLaw r.isLaw
  have hs : ∀ F : r.Ω → ℕ, 0 < supportCard r.μ F := fun F =>
    card_pos.mpr ⟨_, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  have hm : 0 < min r.cardC r.cardD := lt_min (hs r.C) (hs r.D)
  have hl := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hu)
  rw [Nat.cast_min] at hl
  rw [← div_le_iff₀ h.1]
  exact (erasure_record_bounds h.1 h.2.1 r).1.trans (add_le_add_right
    ((condInfoAt_le_log r (e := (false, false)) h.1).trans hl) _)

theorem fixed_cap (hk : 2 ≤ k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, cappedDeficit ε k 0 < erasureDeficit ε 1 ∧
      cappedDeficit ε 0 k < erasureDeficit ε 1 := by
  filter_upwards [scale_eventually (exp (25 + log k))] with ε h
  have he := h.1.1
  have hl := Real.log_lt_log (exp_pos _) h.2
  rw [Real.log_exp] at hl
  have hu := finite_cap_upper h.1 (Or.inr hk) (Or.inl rfl) (Or.inl ⟨rfl, hk⟩)
  have hv := finite_cap_upper h.1 (Or.inl rfl) (Or.inr hk) (Or.inr ⟨rfl, hk⟩)
  have hm := (abs_le.mp (single_bounds h.1)).1
  constructor <;> rw [← div_lt_div_iff_of_pos_right he] <;> linarith

theorem least_cap {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1) (h : OddsAtLeastSixteen ε)
    (hpow : 4 * exp 29 ≤ logScale ε ^ (1 - θ)) :
    ∃ k : ℕ, IsLeast {j | CapRetains ε θ j} k ∧
      exp (-24) * logScale ε ^ θ ≤ (k : ℝ) ∧ k ≤ ⌈exp 29 * logScale ε ^ θ⌉₊ := by
  let L := logScale ε
  obtain ⟨ha, haL, hL⟩ := scale_bounds h
  have hL1 : 2 ≤ L := ha.trans haL
  have hL0 : 0 < L := by linarith
  have hP : 1 ≤ L ^ θ := Real.one_le_rpow (by linarith) ht.le
  let x := exp 29 * L ^ θ
  let n := ⌈x⌉₊
  have hx : 2 ≤ x := by
    unfold x
    nlinarith [Real.add_one_le_exp 29]
  have hx' : 4 * x ≤ L := by
    have e : L ^ (1 - θ) * L ^ θ = L := by
      rw [← Real.rpow_add hL0, sub_add_cancel, Real.rpow_one]
    rw [show 4 * x = 4 * exp 29 * L ^ θ by unfold x; ring]
    exact (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ L ^ θ)).trans e.le
  have hn : x ≤ n := Nat.le_ceil _
  have hn' : (n : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn2 : 2 ≤ n := by exact_mod_cast hx.trans hn
  have hna : (n : ℝ) ≤ log (odds ε) := by change L ≤ _ at hL; linarith
  have hlow := capped_lower h (Or.inr hn2) (Or.inr hn2)
  simp only [capMin, show n ≠ 0 by omega, ite_false, min_eq_left hna, min_self] at hlow
  have hlog := Real.log_le_log (show 0 < x by linarith) hn
  unfold x at hlog
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow hL0] at hlog
  have he := h.1
  have hsingle : |erasureDeficit ε 1 / ε - log L| ≤ 15 := single_bounds h
  obtain ⟨hlo, hup⟩ := abs_le.mp hsingle
  have hnret : CapRetains ε θ n := by
    refine ⟨hn2, ?_⟩
    rw [← div_le_div_iff_of_pos_right he, mul_div_assoc]
    nlinarith
  have hnex : ∃ k, CapRetains ε θ k := ⟨n, hnret⟩
  let j := Nat.find hnex
  have hj : CapRetains ε θ j := Nat.find_spec hnex
  refine ⟨j, ⟨hj, fun k hk => Nat.find_min' hnex hk⟩, ?_, Nat.find_min' hnex hnret⟩
  have hj2 := hj.1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hu := finite_cap_upper h (Or.inr hj2) (Or.inr hj2) (Or.inl ⟨rfl, hj2⟩)
  have hv := (div_le_div_of_nonneg_right hj.2 he.le).trans hu
  rw [mul_div_assoc] at hv
  change exp (-24) * L ^ θ ≤ _
  rw [← Real.log_le_log_iff (by positivity) hj0, Real.log_mul (by positivity)
    (by positivity), Real.log_exp, Real.log_rpow hL0]
  nlinarith

end Alphabet

end B0184

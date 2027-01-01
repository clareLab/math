module

public import B0184.Alphabet.Threshold

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

open Alphabet

theorem cap_exists {ε θ : ℝ} (he : 0 < ε) (h1 : ε < 1) (ht : 0 < θ) (ht' : θ < 1) :
    ∃ k : ℕ, IsLeast {j | CapRetains ε θ j} k := by
  have hex : ∃ k, CapRetains ε θ k := by
    have hsup : ∃ r : Extension (erasure ε), θ * erasureDeficit ε 1 ≤ r.ingletonDeficit := by
      obtain ⟨r, _, _, hr⟩ := exists_zero he h1
      by_cases hp : 0 < erasureDeficit ε 1
      · by_contra! h
        have : cappedDeficit ε 0 0 ≤ θ * erasureDeficit ε 1 := by
          apply csSup_le (values_nonempty he h1 (Or.inl rfl) (Or.inl rfl))
          rintro _ ⟨s, _, _, rfl⟩
          exact (h s).le
        rw [uncapped he h1] at this
        exact (mul_lt_of_lt_one_left hp ht').not_ge this
      · exact ⟨r, (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hp)).trans_eq hr.symm⟩
    obtain ⟨r, hr⟩ := hsup
    let k := max 2 (max r.cardC r.cardD)
    refine ⟨k, le_max_left _ _, hr.trans (le_csSup (values_bounded he h1 k k) ?_)⟩
    exact ⟨r, Or.inr (le_max_of_le_right (le_max_left _ _)),
      Or.inr (le_max_of_le_right (le_max_right _ _)), rfl⟩
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ hj => Nat.find_min' hex hj⟩

theorem cap_loss {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) (h1 : ε < 1)
    (hL : exp 24 * k < logScale ε) :
    cappedDeficit ε k 0 < erasureDeficit ε 1 ∧ cappedDeficit ε 0 k < erasureDeficit ε 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : OddsAtLeastSixteen ε := by
    refine ⟨he, h1, ?_⟩
    have hx : 32 < logScale ε := by
      nlinarith [Real.add_one_le_exp (24 : ℝ)]
    unfold logScale at hx
    rw [odds, le_div_iff₀ (by positivity)]
    have hb := Real.log_le_sub_one_of_pos (one_div_pos.mpr he)
    have hc : 33 < 1 / ε := by linarith
    rw [lt_div_iff₀ he] at hc
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hl := Real.log_lt_log (by positivity) hL
  rw [Real.log_mul (by positivity) hk0.ne', Real.log_exp] at hl
  have hu := finite_cap_upper h (Or.inr hk) (Or.inl rfl) (Or.inl ⟨rfl, hk⟩)
  have hv := finite_cap_upper h (Or.inl rfl) (Or.inr hk) (Or.inr ⟨rfl, hk⟩)
  have hm := (abs_le.mp (single_bounds h)).1
  constructor <;> rw [← div_lt_div_iff_of_pos_right he] <;> linarith

theorem alphabet_growth : Statements.AlphabetGrowth := by
  refine ⟨fun _ he h1 => ⟨uncapped he h1, fun _ ht ht' => cap_exists he h1 ht ht'⟩,
    fun _ hk _ he h1 => cap_loss hk he h1, fun _ h h1 => erasure_record_bounds h h1, fun ε h => ?_,
    fun _ hk => fixed_cap hk, fun _ ht ht' _ h => least_cap ht ht' h⟩
  refine ⟨fun j k hj hk => ?_, (single_bounds h).trans (by norm_num),
    fun B => near_optimal h B, ?_⟩
  · constructor <;> linarith [capped_lower h hj hk, capped_upper h hj hk]
  · obtain ⟨r, hc, hd, hr⟩ := exists_near_optimal h
    exact ⟨r, by linarith, by linarith, by linarith [h.1]⟩

end B0184

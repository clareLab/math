module

public import B0184.Length.Upper
public import B0184.Finite.Restriction

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

namespace Length

variable {ε : ℝ} {m : ℕ}

open PositionLists

theorem low_mass (he : 0 < ε) (h1 : ε < 1) (hm : 0 < m) (g : PositionLists m) :
    prob (power (erasure ε) m) (fun z => erasureCount z ≤ 1) = lowMass ε m := by
  let p := √(errorShare ε m)
  have ha := errorShare_mem hm he h1
  have hp : p ^ 2 = errorShare ε m := Real.sq_sqrt ha.1.le
  have hw : IsLaw (g.flagWeight p) :=
    g.isLaw_flagWeight ⟨Real.sqrt_nonneg _, by nlinarith [ha.2]⟩
  have hs := congrArg (fun f : Bits m × Bits m → ℝ => ∑ z, f z)
    (funext (g.restricted_cell hm he h1 hp))
  change (∑ z, lowMass ε m * law (g.flagWeight p) (fun w => (g.u w, complement (g.v w))) z) =
    ∑ z, (if erasureCount z ≤ 1 then power (erasure ε) m z else 0) at hs
  rw [← mul_sum, law_sum, hw.2, mul_one, ← sum_filter] at hs
  rw [prob, hs]
  congr 1
  ext z
  simp

theorem one_prob (he : 0 < ε) (h1 : ε < 1) (m : ℕ) :
    m * ε * (1 - m * ε) ≤ oneErasureProb ε m ∧ oneErasureProb ε m ≤ m * ε := by
  have hh : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
  unfold oneErasureProb
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [(power_bounds he h1 (m - 1)).2]
  · exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by linarith) (by linarith))

theorem rare_entropy {r β : ℝ} (he : 0 < ε) (he' : ε ≤ r) (hL : 64 ≤ logScale ε)
    (hβ : 0 ≤ β) (hβ' : β ≤ r ^ 2) (hb : β < 1) :
    binEntropy β ≤ 3 * r ^ 2 * logScale ε := by
  rcases hβ.eq_or_lt with h | h
  · rw [← h, Real.binEntropy_zero]
    have : 0 < logScale ε := by linarith
    positivity
  have hlog := Real.log_le_sub_one_of_pos (show 0 < ε ^ 2 / β by positivity)
  rw [Real.log_div (by positivity) h.ne', Real.log_pow, Nat.cast_ofNat] at hlog
  have ht := mul_le_mul_of_nonneg_right hlog h.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne'] at ht
  have hu := binEntropy_le hb
  rw [one_div, Real.log_inv] at hu
  rw [logScale, one_div, Real.log_inv] at hL ⊢
  nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg r),
    mul_le_mul_of_nonneg_right hβ' (show 0 ≤ -log ε by linarith)]

theorem short_lower (h : ScaleAtLeastSixtyFour ε) (hm : 0 < m)
    (hr : (m : ℝ) * ε ≤ 1 / logScale ε ^ 2) :
    log m - 30 * (1 + √(log (2 * (m : ℝ)))) ≤ erasureDeficit ε m / ε := by
  have he := h.1
  have h1 := h.2.1
  have hl := h.2.2
  have hp := isLaw_erasure he.le h1.le
  have hP := isLaw_power hp m
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  obtain ⟨g, hg⟩ := exists_sphereLists_sqrt hm
  obtain ⟨r, hr'⟩ := separate_flags hm g he h1
  have hb := low_mass he h1 hm g
  have hb0 := lowMass_pos he h1 m
  have hb1 : lowMass ε m ≤ 1 := by
    rw [← hb, prob, ← hP.2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hP.1 _
  have hx := deficit_restrict hP _ _ hb hb0 r
  have hd := mul_le_mul_of_nonneg_left hr' hb0.le
  rw [← mul_assoc, errorShare_eq hm he h1] at hd
  have ht := one_prob he h1 m
  have hβ : 1 - lowMass ε m ≤ (m * ε) ^ 2 := by
    rw [lowMass]
    linarith [ht.1, (power_bounds he h1 m).2]
  have hent := rare_entropy he (le_mul_of_one_le_left he.le hm') hl
    (sub_nonneg.mpr hb1) hβ (by linarith)
  have hsym : binEntropy (1 - lowMass ε m) = binEntropy (lowMass ε m) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub, sub_sub_cancel, add_comm]
  rw [hsym] at hent
  obtain ⟨hs, hs'⟩ := small_product h hr
  have hmL : log m ≤ logScale ε :=
    Real.log_le_log (by linarith) ((le_div_iff₀ he).mpr (by linarith))
  have hz : 0 ≤ oneErasureProb ε m := by
    unfold oneErasureProb
    have := sub_pos.mpr h1
    positivity
  have ht1 := mul_le_mul_of_nonneg_right ht.1 (Real.log_nonneg hm')
  have ht2 := mul_le_mul_of_nonneg_right ht.2 (Real.sqrt_nonneg (log (2 * (m : ℝ))))
  have ht3 := mul_le_mul_of_nonneg_right hmL (sq_nonneg (m * ε))
  have ht4 := mul_le_mul_of_nonneg_left hs' (show 0 ≤ m * ε by positivity)
  have ht5 := mul_le_mul_of_nonneg_left hg hz
  have ht6 := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9]) hz
  have hmid : m * ε * (log m - 30 * (1 + √(log (2 * (m : ℝ))))) ≤
      m * M (erasure ε) - T (power (erasure ε) m) := by
    rw [M_power hp] at hx
    rw [sq] at ht3 hent
    have hy : oneErasureProb ε m * (g.deficit - (1 + 4 * log 2)) -
        2 * binEntropy (lowMass ε m) ≤ m * M (erasure ε) - T (power (erasure ε) m) :=
      (sub_le_sub_right hd _).trans hx
    linarith only [hy, hent, ht1, ht2, ht3, ht4, ht5, ht6, ht.2, hz,
      mul_nonneg hz (Real.sqrt_nonneg (log (2 * (m : ℝ))))]
  rw [le_div_iff₀ he, erasureDeficit, deficitRate, rate, le_sub_comm, div_le_iff₀ (by linarith)]
  linarith only [hmid]

end Length

end B0184

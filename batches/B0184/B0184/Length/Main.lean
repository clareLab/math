module

public import B0184.Length.Limit

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical Filter Topology

namespace Length

variable {ε : ℝ} {m : ℕ}

theorem profile_error (h : ScaleAtLeastSixtyFour ε) :
    (⨆ j : ℕ, |erasureDeficit ε (j + 1) / (ε * logScale ε) -
      min 1 (log ((j : ℝ) + 1) / logScale ε)|) ≤ 49 / √(logScale ε) := by
  have hp : 0 < logScale ε := by linarith [h.2.2]
  let f : ℕ → ℝ := fun j => |erasureDeficit ε (j + 1) / (ε * logScale ε) -
    min 1 (log ((j : ℝ) + 1) / logScale ε)|
  have hu : ∀ j, f j ≤ 49 * √(logScale ε) / logScale ε := by
    intro j
    rw [le_div_iff₀ hp]
    have he : min 1 (log ((j : ℝ) + 1) / logScale ε) * logScale ε =
        lengthProfile ε (j + 1) := by
      rw [lengthProfile, Nat.cast_add, Nat.cast_one, min_mul_of_nonneg _ _ hp.le,
        one_mul, div_mul_cancel₀ _ hp.ne']
    unfold f
    conv_lhs => rhs; rw [← abs_of_pos hp]
    rw [← abs_mul, sub_mul, he, ← div_div, div_mul_cancel₀ _ hp.ne']
    exact uniform_bound h (Nat.succ_pos j)
  refine (ciSup_le hu).trans_eq ?_
  rw [div_eq_div_iff hp.ne' (Real.sqrt_pos.mpr hp).ne', mul_assoc, ← sq, Real.sq_sqrt hp.le]

theorem failure_threshold {k : ℕ} (hk0 : 0 < k) {θ : ℝ} (ht : 0 < θ)
    (he0 : 0 < ε) (h1 : ε < 1) (hs0 : log k + 100 < min θ 1 * √(logScale ε))
    (hm : 0 < m) (hmk : m ≤ k) :
    erasureDeficit ε m < θ * erasureDeficitLimit ε ∧ Tinf (erasure ε) < rate (erasure ε) m := by
  let t := min θ 1
  have ht0 : 0 < t := lt_min ht one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have hs : (log k + 100) / t < √(logScale ε) := (div_lt_iff₀' ht0).mpr hs0
  have h : ScaleAtLeastSixtyFour ε := by
    have hu := mul_le_of_le_one_left (Real.sqrt_nonneg (logScale ε)) ht1
    have hl := Real.log_nonneg (Nat.one_le_cast.mpr hk0 : (1 : ℝ) ≤ k)
    have hp : 0 < logScale ε := Real.log_pos ((one_lt_div he0).mpr h1)
    change log k + 100 < t * √(logScale ε) at hs0
    have : 100 < √(logScale ε) := by linarith
    exact ⟨he0, h1, by nlinarith [Real.sq_sqrt hp.le]⟩
  have h8 := (scale_sqrt h).1
  have he := h.1
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmk)
  have hk := Real.log_nonneg (Nat.one_le_cast.mpr (hm.trans_le hmk) : (1 : ℝ) ≤ k)
  have hh := (abs_le.mp (uniform_bound h hm)).2
  have hh' : lengthProfile ε m ≤ log k := (min_le_right _ _).trans hlog
  rw [div_lt_iff₀ ht0] at hs
  have hs' := mul_lt_mul_of_pos_left hs (show 0 < √(logScale ε) by linarith)
  rw [← mul_assoc, ← sq, Real.sq_sqrt (show 0 ≤ logScale ε by linarith [h.2.2])] at hs'
  have hu : erasureDeficit ε m < t * erasureDeficitLimit ε := by
    rw [← div_lt_div_iff_of_pos_right he, mul_div_assoc]
    nlinarith only [hh, hh', hs', h8, hk, ht1,
      mul_le_mul_of_nonneg_left (limit_bounds h).1 ht0.le]
  have hv := (deficit_nonneg he h.2.1).trans (single_le he h.2.1 hm)
  have hp : 0 < erasureDeficitLimit ε := pos_of_mul_pos_right (hv.trans_lt hu) ht0.le
  refine ⟨hu.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le), ?_⟩
  have hi := hu.trans_le (mul_le_of_le_one_left hp.le ht1)
  unfold erasureDeficit erasureDeficitLimit deficitRate deficitLimit at hi
  linarith

theorem uniform_limit :
    Tendsto (fun ε : ℝ => ⨆ j : ℕ, |erasureDeficit ε (j + 1) / (ε * logScale ε) -
      min 1 (log ((j : ℝ) + 1) / logScale ε)|) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_small (C := 49)
  filter_upwards [scale_large 0] with ε h
  have hp : 0 < logScale ε := by linarith [h.1.2.2]
  let f : ℕ → ℝ := fun j => |erasureDeficit ε (j + 1) / (ε * logScale ε) -
    min 1 (log ((j : ℝ) + 1) / logScale ε)|
  have hu : ∀ j, f j ≤ 49 * √(logScale ε) / logScale ε := by
    intro j
    rw [le_div_iff₀ hp]
    have he : min 1 (log ((j : ℝ) + 1) / logScale ε) * logScale ε =
        lengthProfile ε (j + 1) := by
      rw [lengthProfile, Nat.cast_add, Nat.cast_one, min_mul_of_nonneg _ _ hp.le,
        one_mul, div_mul_cancel₀ _ hp.ne']
    unfold f
    conv_lhs => rhs; rw [← abs_of_pos hp]
    rw [← abs_mul, sub_mul, he, ← div_div, div_mul_cancel₀ _ hp.ne']
    exact uniform_bound h.1 (Nat.succ_pos j)
  have hlo : 0 ≤ ⨆ j, f j :=
    (show 0 ≤ f 0 from abs_nonneg _).trans (le_ciSup (show BddAbove (Set.range f) from
      ⟨_, Set.forall_mem_range.mpr hu⟩) 0)
  change |(⨆ j, f j) - 0| * logScale ε ≤ _
  rw [sub_zero, abs_of_nonneg hlo]
  exact (le_div_iff₀ hp).mp (ciSup_le hu)

end Length

open Length

theorem length_profile : Statements.LengthProfile := by
  refine ⟨fun _ h _ hm hr => short_bounds h hm hr, fun _ hm => fixed_length hm,
    fun ε h => ?_, fun k _ ht => fixed_failure k ht, fun ε h _ hm => ?_, uniform_limit,
    fun _ ht ht' => ⟨fun _ he h1 => least_length ht ht' he h1,
      fun _ h htL => least_bound ht ht' h htL, least_limit ht ht'⟩⟩
  · have he := h.1
    have hs := (scale_sqrt h).1
    obtain ⟨ha, hb⟩ := limit_bounds h
    refine ⟨by linarith, hb, ?_⟩
    rw [le_div_iff₀ he] at ha
    rw [div_le_iff₀ he] at hb
    unfold erasureDeficitLimit deficitLimit at ha hb
    rw [abs_le]
    constructor <;> nlinarith
  · exact (uniform_bound h hm).trans (by nlinarith [Real.sqrt_nonneg (logScale ε)])

end B0184

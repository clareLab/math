module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace B0142

open Real Set Filter Topology

theorem div_tanh_eq (z : ℝ) : z / tanh z = z * cosh z / sinh z := by
  rw [tanh_eq_sinh_div_cosh, div_div_eq_mul_div]

theorem sinh_lt_mul_cosh {z : ℝ} (hz : 0 < z) : sinh z < z * cosh z := by
  have hd : ∀ x, HasDerivAt (fun t ↦ t * cosh t - sinh t) (x * sinh x) x := by
    intro x
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
    convert h using 1
    ring
  have hmono : StrictMonoOn (fun t ↦ t * cosh t - sinh t) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ fun x hx ↦ ?_
    · exact ((continuous_id.mul continuous_cosh).sub continuous_sinh).continuousOn
    · rw [interior_Ici] at hx
      rw [(hd x).deriv]
      exact mul_pos hx (sinh_pos_iff.2 hx)
  have h := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hz.le) hz
  simp only [zero_mul, sinh_zero, sub_zero] at h
  linarith

theorem continuousOn_logCosh_sub : ContinuousOn
    (fun z ↦ 2 * log (cosh z) - z * cosh z / sinh z) (Ioi 0) :=
  ((continuous_cosh.log fun x ↦ (cosh_pos x).ne').const_mul 2).continuousOn.sub
    ((continuous_id.mul continuous_cosh).continuousOn.div continuous_sinh.continuousOn
      fun _ hx ↦ (sinh_pos_iff.2 hx).ne')

theorem strictMonoOn_logCosh_sub : StrictMonoOn
    (fun z ↦ 2 * log (cosh z) - z * cosh z / sinh z) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_logCosh_sub fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  have hs : 0 < sinh x := sinh_pos_iff.2 hx
  have hc : 0 < cosh x := cosh_pos x
  have h : HasDerivAt (fun z ↦ 2 * log (cosh z) - z * cosh z / sinh z)
      (2 * (sinh x / cosh x) - ((1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x) /
        sinh x ^ 2) x := (((hasDerivAt_cosh x).log hc.ne').const_mul 2).sub
    (((hasDerivAt_id' x).mul (hasDerivAt_cosh x)).div (hasDerivAt_sinh x) hs.ne')
  rw [h.deriv]
  have hc2 := cosh_sq x
  have hk := sinh_lt_mul_cosh hx
  have key : ((1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x) * cosh x <
      2 * sinh x * sinh x ^ 2 := by
    have e : 2 * sinh x * sinh x ^ 2 - ((1 * cosh x + x * sinh x) * sinh x -
        x * cosh x * cosh x) * cosh x = sinh x ^ 3 + (x * cosh x - sinh x) := by
      linear_combination (x * cosh x - sinh x) * hc2
    nlinarith [pow_pos hs 3]
  have h2 : ((1 * cosh x + x * sinh x) * sinh x - x * cosh x * cosh x) / sinh x ^ 2 <
      2 * (sinh x / cosh x) := by
    rw [← mul_div_assoc, div_lt_div_iff₀ (pow_pos hs 2) hc]
    linarith
  linarith

theorem logCosh_sub_half_neg :
    2 * log (cosh (1 / 2)) - 1 / 2 * cosh (1 / 2) / sinh (1 / 2) < 0 := by
  have hz : (0 : ℝ) < 1 / 2 := by norm_num
  have hs : 0 < sinh (1 / 2) := sinh_pos_iff.2 hz
  have h1 : 1 ≤ 1 / 2 * cosh (1 / 2) / sinh (1 / 2) := by
    rw [le_div_iff₀ hs, one_mul]
    exact (sinh_lt_mul_cosh hz).le
  have h2 : log (cosh (1 / 2)) < 1 / 2 := by
    rw [log_lt_iff_lt_exp (cosh_pos _), cosh_eq]
    have : exp (-(1 / 2)) < exp (1 / 2) := exp_lt_exp.2 (by norm_num)
    linarith
  linarith

theorem logCosh_sub_two_pos : 0 < 2 * log (cosh 2) - 2 * cosh 2 / sinh 2 := by
  have he : 3 ≤ exp 2 := by
    have := add_one_le_exp (2 : ℝ)
    linarith
  have hne : 0 < exp (-2) := exp_pos _
  have hprod : exp 2 * exp (-2) = 1 := by rw [← exp_add]; norm_num
  have hs : 0 < sinh 2 := sinh_pos_iff.2 (by norm_num)
  have h1 : 2 * cosh 2 / sinh 2 < 2.6 := by
    rw [div_lt_iff₀ hs, cosh_eq, sinh_eq]
    nlinarith
  have h2 : 2 - log 2 < log (cosh 2) := by
    rw [lt_log_iff_exp_lt (cosh_pos _), exp_sub, exp_log (by norm_num), cosh_eq]
    linarith
  have h3 := log_two_lt_d9
  norm_num at h3
  linarith

theorem existsUnique_logCosh_root : ∃! z : ℝ, 0 < z ∧ 2 * log (cosh z) = z / tanh z := by
  have hex : ∃ z ∈ Icc (1 / 2 : ℝ) 2, 2 * log (cosh z) - z * cosh z / sinh z = 0 := by
    have hc : ContinuousOn (fun z ↦ 2 * log (cosh z) - z * cosh z / sinh z) (Icc (1 / 2) 2) :=
      continuousOn_logCosh_sub.mono fun x hx ↦ mem_Ioi.2 (by linarith [hx.1])
    have := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 2) hc
    exact this ⟨logCosh_sub_half_neg.le, logCosh_sub_two_pos.le⟩
  obtain ⟨z, hz, hz0⟩ := hex
  have hzpos : 0 < z := by linarith [hz.1]
  refine ⟨z, ⟨hzpos, ?_⟩, fun w ⟨hw, hw0⟩ ↦ ?_⟩
  · rw [div_tanh_eq]
    linarith
  · rw [div_tanh_eq] at hw0
    exact strictMonoOn_logCosh_sub.injOn hw hzpos (by linarith)

end B0142

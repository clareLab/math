module

public import B0142.Detection.Root
public import B0142.Detection.Roots
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace B0142

open Real Set Filter Topology

theorem mixtureDensity_neg_sub (a h x : ℝ) :
    mixtureDensity a h (-x) - mixtureDensity a h x =
      exp (-((a - h) ^ 2 / 2)) * sinh ((a - h) * x) -
        exp (-((a + h) ^ 2 / 2)) * sinh ((a + h) * x) := by
  simp only [mixtureDensity, sinh_eq, mul_sub, mul_div_assoc', ← exp_add]
  ring_nf

theorem mixtureDensity_zero_shift (a x : ℝ) :
    mixtureDensity a 0 x = exp (-(a ^ 2 / 2)) * cosh (a * x) := by
  simp only [mixtureDensity, cosh_eq, mul_add, mul_div_assoc', ← exp_add]
  ring_nf

theorem root_sum_pos_of_one_lt {a h : ℝ} (ha : 0 < a) (hh : |h| < a)
    (h1 : 1 < mixtureDensity a h (-positiveRoot a h)) :
    0 < positiveRoot a h + negativeRoot a h := by
  by_contra hc
  push Not at hc
  have hh' : |-h| < a := by rwa [abs_neg]
  obtain ⟨hs, -⟩ := positiveRoot_spec ha hh
  have : mixtureDensity a h (-positiveRoot a h) ≤ 1 := by
    rw [mixtureDensity_neg]
    refine mixtureDensity_le_one_of_le_positiveRoot ha hh' hs.le ?_
    rw [negativeRoot] at hc
    linarith
  linarith

theorem hasDerivAt_exp_mul_sinh (w x : ℝ) :
    HasDerivAt (fun w ↦ exp (-(w ^ 2 / 2)) * sinh (w * x))
      (exp (-(w ^ 2 / 2)) * (x * cosh (w * x) - w * sinh (w * x))) w := by
  have := (((hasDerivAt_pow 2 w).div_const 2).neg.exp).mul
    (((hasDerivAt_id' w).mul_const x).sinh)
  convert this using 1
  simp only [Nat.cast_ofNat, one_mul, Pi.neg_apply]
  ring

theorem cosh_positiveRoot_zero {a : ℝ} (ha : 0 < a) :
    cosh (a * positiveRoot a 0) = exp (a ^ 2 / 2) := by
  obtain ⟨-, hs1⟩ := positiveRoot_spec ha (by rwa [abs_zero])
  rw [mixtureDensity_zero_shift] at hs1
  have e : exp (a ^ 2 / 2) * exp (-(a ^ 2 / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  calc cosh (a * positiveRoot a 0)
      = exp (a ^ 2 / 2) * (exp (-(a ^ 2 / 2)) * cosh (a * positiveRoot a 0)) := by
        rw [← mul_assoc, e, one_mul]
    _ = exp (a ^ 2 / 2) := by rw [hs1, mul_one]

theorem positiveRoot_zero_lt {a z : ℝ} (hz : 0 < z) (hroot : 2 * log (cosh z) = z / tanh z)
    (ha : √(2 * log (cosh z)) < a) :
    positiveRoot a 0 * cosh (a * positiveRoot a 0) < a * sinh (a * positiveRoot a 0) := by
  have ha0 : 0 < a := (sqrt_nonneg _).trans_lt ha
  obtain ⟨hs, -⟩ := positiveRoot_spec ha0 (by rwa [abs_zero])
  set s := positiveRoot a 0
  have hc := cosh_positiveRoot_zero ha0
  have hy : 0 < a * s := mul_pos ha0 hs
  have hlog : 2 * log (cosh (a * s)) = a ^ 2 := by
    rw [hc, log_exp]
    ring
  have ha2 : 2 * log (cosh z) < a ^ 2 := (sqrt_lt' ha0).1 ha
  have hzz : z < a * s := by
    have h1 : log (cosh z) < log (cosh (a * s)) := by linarith
    have h2 := (log_lt_log_iff (cosh_pos _) (cosh_pos _)).1 h1
    rw [cosh_lt_cosh, abs_of_pos hz, abs_of_pos hy] at h2
    exact h2
  have hg : 2 * log (cosh z) - z * cosh z / sinh z <
      2 * log (cosh (a * s)) - a * s * cosh (a * s) / sinh (a * s) :=
    strictMonoOn_logCosh_sub (mem_Ioi.2 hz) (mem_Ioi.2 hy) hzz
  rw [div_tanh_eq] at hroot
  have hsh : 0 < sinh (a * s) := sinh_pos_iff.2 hy
  have h3 : a * s * cosh (a * s) / sinh (a * s) < a ^ 2 := by linarith
  rw [div_lt_iff₀ hsh] at h3
  nlinarith

theorem exists_root_sum_pos {a z : ℝ} (hz : 0 < z) (hroot : 2 * log (cosh z) = z / tanh z)
    (ha : √(2 * log (cosh z)) < a) :
    ∃ η > 0, η ≤ a ∧ ∀ h ∈ Ioo 0 η, 0 < positiveRoot a h + negativeRoot a h := by
  have ha0 : 0 < a := (sqrt_nonneg _).trans_lt ha
  set s₀ := positiveRoot a 0
  set D : ℝ × ℝ → ℝ := fun p ↦
    exp (-(p.1 ^ 2 / 2)) * (p.2 * cosh (p.1 * p.2) - p.1 * sinh (p.1 * p.2)) with hD
  have hDc : Continuous D := by
    rw [hD]
    fun_prop
  have hD0 : D (a, s₀) < 0 := by
    simp only [hD]
    exact mul_neg_of_pos_of_neg (exp_pos _)
      (sub_neg.2 (positiveRoot_zero_lt hz hroot ha))
  have ev := hDc.continuousAt.eventually (gt_mem_nhds hD0)
  rw [Metric.eventually_nhds_iff] at ev
  obtain ⟨ε, hε, hεD⟩ := ev
  have hcont := Metric.continuousOn_iff.1 (continuousOn_positiveRoot ha0) 0
    ⟨by linarith, ha0⟩ ε hε
  obtain ⟨δ, hδ, hδs⟩ := hcont
  refine ⟨min (min δ ε) a, lt_min (lt_min hδ hε) ha0, min_le_right _ _, fun h hh ↦ ?_⟩
  have hhδ : h < δ := hh.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hhε : h < ε := hh.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hha : h < a := hh.2.trans_le (min_le_right _ _)
  have hh' : |h| < a := by rw [abs_of_pos hh.1]; exact hha
  have hsd := hδs h ⟨by linarith [hh.1], hha⟩ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hhδ)
  obtain ⟨hs, hs1⟩ := positiveRoot_spec ha0 hh'
  set s := positiveRoot a h
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope
    (fun w ↦ exp (-(w ^ 2 / 2)) * sinh (w * s))
    (fun w ↦ exp (-(w ^ 2 / 2)) * (s * cosh (w * s) - w * sinh (w * s)))
    (by linarith [hh.1] : a - h < a + h)
    (fun w _ ↦ (hasDerivAt_exp_mul_sinh w s).continuousAt.continuousWithinAt)
    (fun w _ ↦ hasDerivAt_exp_mul_sinh w s)
  have hneg : D (ξ, s) < 0 := by
    refine hεD ?_
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, hsd⟩
    show dist ξ a < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hξ.1, hξ.2]
  simp only [hD] at hneg
  have hξe' : exp (-(ξ ^ 2 / 2)) * (s * cosh (ξ * s) - ξ * sinh (ξ * s)) =
      (exp (-((a + h) ^ 2 / 2)) * sinh ((a + h) * s) -
        exp (-((a - h) ^ 2 / 2)) * sinh ((a - h) * s)) / (a + h - (a - h)) := hξe
  rw [hξe'] at hneg
  have h2h : 0 < a + h - (a - h) := by linarith [hh.1]
  have hdiff : exp (-((a + h) ^ 2 / 2)) * sinh ((a + h) * s) -
      exp (-((a - h) ^ 2 / 2)) * sinh ((a - h) * s) < 0 := by
    rcases div_neg_iff.1 hneg with ⟨-, h3⟩ | ⟨h3, -⟩
    · linarith
    · exact h3
  have key := mixtureDensity_neg_sub a h s
  refine root_sum_pos_of_one_lt ha0 hh' ?_
  linarith

end B0142

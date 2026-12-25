module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace B0127

open Polynomial Filter Topology

theorem mul_neg_of_slope {a b l r : ℝ} (ha : 0 < a * b) (hl : l < 0) (hr : 0 < r) :
    a * l * (b * r) < 0 := by
  have e : a * l * (b * r) = (a * b) * (l * r) := by ring
  rw [e]
  exact mul_neg_of_pos_of_neg ha (mul_neg_of_neg_of_pos hl hr)

theorem exists_rat_eval_mul_neg {q : ℝ[X]} {θ : ℝ} (h0 : q.eval θ = 0)
    (h1 : q.derivative.eval θ ≠ 0) : ∃ l r : ℚ, q.eval (l : ℝ) * q.eval (r : ℝ) < 0 := by
  set d := q.derivative.eval θ
  have hs : Tendsto (slope (fun z => q.eval z) θ) (𝓝[≠] θ) (𝓝 d) :=
    (q.hasDerivAt θ).tendsto_slope
  have hopen : {s : ℝ | 0 < s * d} ∈ 𝓝 d := by
    have hd : 0 < d * d := mul_self_pos.mpr h1
    exact (isOpen_lt continuous_const (continuous_id.mul continuous_const)).mem_nhds hd
  have hev := hs hopen
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  have key : ∀ z : ℝ, z ≠ θ → |z - θ| < ε → q.eval z = slope (fun z => q.eval z) θ z * (z - θ) ∧
      0 < slope (fun z => q.eval z) θ z * d := fun z hz hzε => by
    refine ⟨?_, hball ⟨?_, hz⟩⟩
    · rw [slope_def_field, h0, sub_zero, div_mul_cancel₀ _ (sub_ne_zero.mpr hz)]
    · rw [Metric.mem_ball, Real.dist_eq]
      exact hzε
  obtain ⟨l, hl1, hl2⟩ := exists_rat_btwn (show θ - ε < θ by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show θ < θ + ε by linarith)
  refine ⟨l, r, ?_⟩
  obtain ⟨el, sl⟩ := key l (ne_of_lt hl2) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨er, sr⟩ := key r (ne_of_gt hr1) (by rw [abs_lt]; constructor <;> linarith)
  rw [el, er]
  set a := slope (fun z => q.eval z) θ (l : ℝ)
  set b := slope (fun z => q.eval z) θ (r : ℝ)
  have hab : 0 < a * b := by
    have := mul_pos sl sr
    have e : a * d * (b * d) = (a * b) * (d * d) := by ring
    rw [e] at this
    exact pos_of_mul_pos_left this (mul_self_nonneg d)
  exact mul_neg_of_slope hab (by linarith) (by linarith)

theorem exists_root_of_eval_mul_neg {q : ℝ[X]} {l r : ℝ} (h : q.eval l * q.eval r < 0) :
    ∃ α : ℝ, q.eval α = 0 := by
  have hc : Continuous fun z => q.eval z := q.continuous
  wlog hlr : l ≤ r generalizing l r
  · exact this (by rw [mul_comm]; exact h) (le_of_not_ge hlr)
  rcases lt_or_gt_of_ne (show q.eval l ≠ 0 from fun h' => by simp [h'] at h) with hl | hl
  · have hr : 0 < q.eval r := by
      by_contra hn
      push Not at hn
      nlinarith
    obtain ⟨α, -, hα⟩ := intermediate_value_Icc hlr hc.continuousOn ⟨hl.le, hr.le⟩
    exact ⟨α, hα⟩
  · have hr : q.eval r < 0 := by
      by_contra hn
      push Not at hn
      nlinarith
    obtain ⟨α, -, hα⟩ := intermediate_value_Icc' hlr hc.continuousOn ⟨hr.le, hl.le⟩
    exact ⟨α, hα⟩

end B0127

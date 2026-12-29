module

public import B0189.MagicSquare.QuadraticOverlap
public import B0189.MagicSquare.FinitePacking
public import B0189.MagicSquare.Radius

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

theorem exp_bound : 72250000000000 ≤ Real.exp 32 := by
  have he : (2718 : ℝ) / 1000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (72250000000000 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 32 := by norm_num
    _ ≤ Real.exp 1 ^ 32 := by gcongr
    _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; norm_num

theorem overlap_threshold {a : ℝ} (ha : 32000001 ≤ a) :
    1 - 1 / 1000000 ≤ ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ := by
  have h : 0 < a - 1 := by linarith
  have hb : Real.exp (-32) ≤ (1 / 8500000 : ℝ) ^ 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [exp_bound]
  have hc : 32 * (a - 1)⁻¹ ≤ 1 / 1000000 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h]
    linarith
  calc
    _ ≤ -32 * (a - 1)⁻¹ + 1 := by linarith
    _ ≤ Real.exp (-32 * (a - 1)⁻¹) := Real.add_one_le_exp _
    _ = (Real.exp (-32)) ^ (a - 1)⁻¹ := by rw [Real.exp_mul]
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hb (by positivity)

theorem graph_radius_lower {a : ℝ} (ha : 32000001 ≤ a) :
    (1 - 1 / 1000000) * 14172 / (59 + 1 / 1000000) ≤ petzRenyiRadius a graph := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
  rw [petzRenyiRadius_eq_sInf_powerTraceValues (by linarith : 1 < a)]
  apply le_csInf (powerTraceValues_nonempty hq graph.refl)
  intro c hc
  let L : ℝ := 14172 / (59 + 1 / 1000000)
  let b : ℝ := 1 / 8500000
  have hb : 0 < b := by unfold b; norm_num
  have hβ : 0 < (b ^ 2) ^ (a - 1)⁻¹ := by positivity
  have hl : 0 < L := by unfold L; norm_num
  have he : L * (b ^ 2) ^ (a - 1)⁻¹ ≤ c := by
    by_contra! h
    obtain ⟨C, h₁, h₂⟩ := exists_between ((div_lt_iff₀ hβ).mpr h)
    obtain ⟨m, r, P, hr, hp, hm, ho⟩ := exists_projections_of_powerTraceValues_sq
      (by rw [graph_order]; decide : 0 < graph.n) hq hb (by unfold b; norm_num)
      hc ((div_lt_iff₀ hβ).mp h₁)
    exact h₂.not_ge ((finite_bound P hr hp ho).trans hm)
  calc
    _ = L * (1 - 1 / 1000000) := by unfold L; ring
    _ ≤ L * (b ^ 2) ^ (a - 1)⁻¹ := mul_le_mul_of_nonneg_left (overlap_threshold ha) hl.le
    _ ≤ c := he

theorem overlap_linear {a : ℝ} (ha : 1 < a) :
    1 - 32 / (a - 1) ≤ ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ := by
  have h : 0 < a - 1 := by linarith
  have hb : Real.exp (-32) ≤ (1 / 8500000 : ℝ) ^ 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [exp_bound]
  rw [div_eq_mul_inv (32 : ℝ)]
  calc
    _ ≤ -32 * (a - 1)⁻¹ + 1 := by linarith
    _ ≤ Real.exp (-32 * (a - 1)⁻¹) := Real.add_one_le_exp _
    _ = (Real.exp (-32)) ^ (a - 1)⁻¹ := by rw [Real.exp_mul]
    _ ≤ _ := Real.rpow_le_rpow (Real.exp_pos _).le hb (by positivity)

theorem graph_radius_linear {a : ℝ} (ha : 1 < a) :
    (1 - 32 / (a - 1)) * 14172 / (59 + 1 / 1000000) ≤ petzRenyiRadius a graph ∧
    14172 / (59 + 1 / 1000000) * ((1 / 8500000 : ℝ) ^ 2) ^ (a - 1)⁻¹ ≤
      petzRenyiRadius a graph := by
  have hq : 0 < (a - 1)⁻¹ := inv_pos.mpr (by linarith)
  rw [petzRenyiRadius_eq_sInf_powerTraceValues (by linarith : 1 < a)]
  let L : ℝ := 14172 / (59 + 1 / 1000000)
  let b : ℝ := 1 / 8500000
  have hb : 0 < b := by unfold b; norm_num
  have hβ : 0 < (b ^ 2) ^ (a - 1)⁻¹ := by positivity
  have hl : 0 < L := by unfold L; norm_num
  have he : L * (b ^ 2) ^ (a - 1)⁻¹ ≤ sInf (powerTraceValues (a - 1)⁻¹ graph.rel) := by
    apply le_csInf (powerTraceValues_nonempty hq graph.refl)
    intro c hc
    by_contra! h
    obtain ⟨C, h₁, h₂⟩ := exists_between ((div_lt_iff₀ hβ).mpr h)
    obtain ⟨m, r, P, hr, hp, hm, ho⟩ := exists_projections_of_powerTraceValues_sq
      (by rw [graph_order]; decide : 0 < graph.n) hq hb (by unfold b; norm_num)
      hc ((div_lt_iff₀ hβ).mp h₁)
    exact h₂.not_ge ((finite_bound P hr hp ho).trans hm)
  refine ⟨?_, he⟩
  calc
    _ = L * (1 - 32 / (a - 1)) := by unfold L; ring
    _ ≤ L * (b ^ 2) ^ (a - 1)⁻¹ := mul_le_mul_of_nonneg_left (overlap_linear ha) hl.le
    _ ≤ _ := he

theorem graph_radius_strict {a : ℝ} (ha : 2429911 ≤ a) :
    215940 / 899 < petzRenyiRadius a graph := by
  refine lt_of_lt_of_le ?_ (graph_radius_linear (by linarith : 1 < a)).1
  have h : 32 / (a - 1) ≤ 32 / 2429910 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left h 1) (by norm_num : (0 : ℝ) ≤ 14172))
    (by norm_num : (0 : ℝ) ≤ 59 + 1 / 1000000))
  norm_num

theorem petzSeparation : PetzSeparation :=
  ⟨graph, graph_spec, graph_order, graph_radius, by norm_num, graph_tracial,
    fun _ ha => (graph_radius_linear ha).1, fun _ ha => (graph_radius_linear ha).2,
    fun _ _ => finite_bound, fun _ ha => graph_radius_strict ha,
    fun _ ha => ⟨graph_radius_lower ha, radius_lt.trans_le (graph_radius_lower ha)⟩⟩

end B0189.MagicSquare

end

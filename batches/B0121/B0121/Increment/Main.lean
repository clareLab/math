module

public import B0121.Increment.Orthogonal
public import B0121.Increment.BestConstant
public import B0121.Increment.FourPoint

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

theorem incrementConstant_two : incrementConstant 2 = 4 / 27 := by
  have hs : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  have e1 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  have e2 : (((2 : ℕ) : ℝ) - 1) / 2 = 1 / 2 := by norm_num
  rw [incrementConstant, e1, e2, Gamma_add_one (by norm_num), Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow]
  calc (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1)) ^ (2 + 1) * (1 / 2 * √π) / √π =
        (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1)) ^ (2 + 1) * (1 / 2) * (√π / √π) := by ring
    _ = 4 / 27 := by
        rw [div_self hs]
        norm_num

theorem orthogonalIncrementConstant_two : orthogonalIncrementConstant 2 = 1 / (3 * π) := by
  have e1 : (((2 : ℕ) : ℝ) + 2) / 2 = 1 + 1 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  rw [orthogonalIncrementConstant, e1, e2, Gamma_add_one one_ne_zero, Gamma_one, Real.rpow_one]
  norm_num

theorem intrinsic_volume_increment : Statements.IntrinsicVolumeIncrement := by
  refine ⟨?_, ?_⟩
  · intro n K hKc _ hball hd p
    obtain ⟨r, hr, hb⟩ := hball
    exact increment_le_of_ball hKc hr hb hd p
  · intro d hd c hc
    have he : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by simp
    obtain ⟨K, hKc, hKv, hKb, hKs, p, hp⟩ :=
      exists_increment_gt (E := EuclideanSpace ℝ (Fin d)) (finrank_euclideanSpace_fin) hd he hc
    refine ⟨K, hKc, hKv, hKb, ?_, p, hp⟩
    rw [bodyDim, hKs, finrank_top, finrank_euclideanSpace_fin]

theorem orthogonal_intrinsic_volume_increment :
    Statements.OrthogonalIntrinsicVolumeIncrement := by
  intro n K hKc _ r hr hb hd u hu1 hu s hs
  have e : 2 * s / r = s / (r / 2) := by rw [div_div_eq_mul_div]; ring
  rw [e]
  exact orthogonal_increment_bounds hKc hr hb hd hu1 hu hs

theorem four_point_intrinsic_volume : Statements.FourPointIntrinsicVolume := by
  intro n a x b h t h0 h1 hΛ
  dsimp only
  have hEq := familyIntrinsicVolume_four_eq (a := a) (x := x) (b := b) (h := h) h0 h1
  have hKc := isCompact_parallelogram x (h - b) t
  obtain ⟨r, hr, hb⟩ := exists_ball_subset_parallelogram h0 h1 hΛ
  have hdim := finrank_span_parallelogram h0 h1 hΛ
  have hd : 1 ≤ Module.finrank ℝ (Submodule.span ℝ (parallelogram x (h - b) t)) := by
    rw [hdim]
    norm_num
  have hs : 0 < √(‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2) := Real.sqrt_pos.2 hΛ
  have h1t : 0 < 1 - t := by linarith
  have hden : 0 < √(‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2) * t * (1 - t) :=
    mul_pos (mul_pos hs h0) h1t
  have hI1 := increment_le_of_ball hKc hr hb hd (b + t • (h - b) - a)
  rw [hdim, incrementConstant_two, polarVolume_parallelogram h0 h1 hΛ] at hI1
  simp only [pairMeanDistance]
  rw [hEq]
  constructor
  · have e : 4 / 27 * (1 / (√(‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2) * t * (1 - t))) *
        ‖b + t • (h - b) - a‖ ^ (2 + 1) = 4 * ‖b + t • (h - b) - a‖ ^ 3 /
          (27 * √(‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2) * t * (1 - t)) := by
      generalize 1 - t = u
      ring
    rw [e] at hI1
    linarith
  · intro hx hy
    by_cases hp0 : b + t • (h - b) - a = 0
    · rw [norm_eq_zero.2 hp0, zero_pow (by norm_num), mul_zero] at hI1
      rw [norm_eq_zero.2 hp0, zero_pow (by norm_num), zero_div]
      linarith
    have hn : 0 < ‖b + t • (h - b) - a‖ := norm_pos_iff.2 hp0
    have hu1 := norm_inv_smul_self hp0
    have hu : ∀ k ∈ parallelogram x (h - b) t,
        ⟪k, ‖b + t • (h - b) - a‖⁻¹ • (b + t • (h - b) - a)⟫ = 0 := by
      intro k hk
      obtain ⟨α, -, β, -, rfl⟩ := mem_parallelogram.1 hk
      have hx' : ⟪x, b + t • (h - b) - a⟫ = 0 := by rw [real_inner_comm]; exact hx
      have hy' : ⟪h - b, b + t • (h - b) - a⟫ = 0 := by rw [real_inner_comm]; exact hy
      rw [real_inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        hx', hy']
      ring
    have hO := (orthogonal_increment_bounds hKc hr hb hd hu1 hu hn).2
    rw [smul_inv_smul₀ hn.ne', hdim, orthogonalIncrementConstant_two,
      polarVolume_parallelogram h0 h1 hΛ] at hO
    have e : 1 / (3 * π) * (1 / (√(‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2) * t * (1 - t))) *
        ‖b + t • (h - b) - a‖ ^ (2 + 1) = ‖b + t • (h - b) - a‖ ^ 3 /
          (3 * π * √(‖x‖ ^ 2 * ‖h - b‖ ^ 2 - ⟪x, h - b⟫ ^ 2) * t * (1 - t)) := by
      generalize 1 - t = u
      ring
    rw [e] at hO
    linarith

end B0121

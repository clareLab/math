module

public import B0130.HalfSpaceStabilityBounds
public import B0130.Comparison
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open B0070

local notation "e₀" => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem measurableSet_Iio_union_Ioo (v : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)} := by
  have h := measurableSet_coord (s := Iio (-v) ∪ Ioo 0 v)
    (measurableSet_Iio.union measurableSet_Ioo)
  simpa only [mem_union, mem_Iio, mem_Ioo] using h

theorem stdGaussian_real_Iio_union_Ioo {v : ℝ} (hv : 0 < v) :
    (γ[1]).real {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)} = 1 / 2 := by
  have h := stdGaussian_real_coord (s := Iio (-v) ∪ Ioo 0 v)
    (measurableSet_Iio.union measurableSet_Ioo)
  simp only [mem_union, mem_Iio, mem_Ioo] at h
  have hd : Disjoint (Iio (-v)) (Ioo 0 v) := by
    refine Set.disjoint_left.2 fun x hx1 hx2 ↦ ?_
    have : x < -v := hx1
    linarith [hx2.1]
  rw [h, gaussianReal_real_eq_setIntegral (measurableSet_Iio.union measurableSet_Ioo),
    setIntegral_union hd measurableSet_Ioo integrable_phi.integrableOn
      integrable_phi.integrableOn, ← integral_Iic_eq_integral_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le]
  have h1 := normalCdf_eq v
  have h2 : ∫ x in Iic (-v), phi x = normalCdf (-v) := rfl
  rw [h2, normalCdf_neg]
  linarith

theorem normalCdf_neg_le_exp {z : ℝ} (hz : 0 ≤ z) : normalCdf (-z) ≤ exp (-z ^ 2 / 2) := by
  rw [normalCdf_neg]
  have h := normalCdf_neg_le_mills z hz
  have hs : 2 ≤ √(2 * π) := by
    have h4 : √(2 ^ 2) ≤ √(2 * π) := Real.sqrt_le_sqrt (by nlinarith [pi_gt_three])
    rwa [Real.sqrt_sq (by norm_num)] at h4
  have hE := exp_pos (-z ^ 2 / 2)
  have hp := phi_pos z
  have hφ : phi z * 2 ≤ exp (-z ^ 2 / 2) := by
    unfold phi
    have h2 : (√(2 * π))⁻¹ * 2 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by linarith)]
      linarith
    nlinarith
  have h2 : 2 * phi z / (1 + z) ≤ 2 * phi z :=
    div_le_self (mul_nonneg zero_le_two hp.le) (by linarith)
  linarith

theorem tendsto_one_sub_inv_nhdsLT : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have h : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
      (continuous_const.sub continuous_id).tendsto 1
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_Ioi.2 (sub_pos.2 hr)

theorem tendsto_normalCdf_neg_div_sq {v : ℝ} (hv : 0 < v) :
    Tendsto (fun r ↦ normalCdf (-(r * v / √(1 - r ^ 2))) / (1 - r) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  set a := v ^ 2 / 16 with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≠ 0 := ha0.ne'
  have hg := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_one_sub_inv_nhdsLT.const_mul_atTop ha0)).div_const (a ^ 2)
  rw [zero_div] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact div_nonneg (normalCdf_nonneg _) (sq_nonneg _)
  · filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with r hr
    obtain ⟨hr1, hr2⟩ := hr
    have h1r : 0 < 1 - r := by linarith
    have h1r' : 1 - r ≠ 0 := h1r.ne'
    have hq : 0 < 1 - r ^ 2 := by nlinarith
    have hs := Real.sqrt_pos.2 hq
    have hz0 : 0 ≤ r * v / √(1 - r ^ 2) := div_nonneg (by nlinarith) hs.le
    have hz2 : (r * v / √(1 - r ^ 2)) ^ 2 = r ^ 2 * v ^ 2 / (1 - r ^ 2) := by
      rw [div_pow, Real.sq_sqrt hq.le, mul_pow]
    have hb : a * (1 - r)⁻¹ ≤ r ^ 2 * v ^ 2 / (1 - r ^ 2) / 2 := by
      have e : a * (1 - r)⁻¹ = v ^ 2 / (16 * (1 - r)) := by
        rw [ha]
        field_simp
      rw [e, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have k : 0 ≤ 16 * r ^ 2 - 2 * (1 + r) := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg v) h1r.le) k]
    have hT : normalCdf (-(r * v / √(1 - r ^ 2))) ≤ exp (-(a * (1 - r)⁻¹)) := by
      refine (normalCdf_neg_le_exp hz0).trans (exp_le_exp.2 ?_)
      rw [hz2]
      linarith
    show _ ≤ (a * (1 - r)⁻¹) ^ 2 * exp (-(a * (1 - r)⁻¹)) / a ^ 2
    calc normalCdf (-(r * v / √(1 - r ^ 2))) / (1 - r) ^ 2
        ≤ exp (-(a * (1 - r)⁻¹)) / (1 - r) ^ 2 :=
          div_le_div_of_nonneg_right hT (sq_nonneg _)
      _ = (a * (1 - r)⁻¹) ^ 2 * exp (-(a * (1 - r)⁻¹)) / a ^ 2 := by
          field_simp

theorem exists_deficit_Iio_union_Ioo_gt {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) :
    ∃ r ρ : ℝ, 0 ≤ r ∧ r < ρ ∧ ρ < 1 ∧
      √(1 - r) * (noiseStability ρ (halfSpace e₀ 0) -
          noiseStability ρ {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)}) <
        √(1 - ρ) * (noiseStability r (halfSpace e₀ 0) -
          noiseStability r {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)}) := by
  have hv2 : v ^ 2 < 1 := by nlinarith
  have hK0 : 0 < exp (-v ^ 2 / 2) / (2 * π * √2) := by positivity
  have hc0 : 0 < (1 - v ^ 2) / (8 * (1 + v ^ 2)) := div_pos (by linarith) (by positivity)
  have hT := (tendsto_normalCdf_neg_div_sq hv0).eventually (gt_mem_nhds
    (show (0 : ℝ) < exp (-v ^ 2 / 2) / (2 * π * √2) * ((1 - v ^ 2) / (8 * (1 + v ^ 2))) / 12
      by positivity))
  obtain ⟨r, hrT, hr0, hr1⟩ := (hT.and (eventually_mem_set.2 <| Ioo_mem_nhdsLT
    (show max (v ^ 2) (1 / 2) < 1 from max_lt hv2 (by norm_num)))).exists
  have hvr : v ^ 2 ≤ r := (le_max_left _ _).trans hr0.le
  have hr2 : (1 / 2 : ℝ) ≤ r := (le_max_right _ _).trans hr0.le
  have h1r : 0 < 1 - r := by linarith
  have hGr := one_sub_normalCdf_sub_noiseStability_ge hvr hr1
  have hDr := deficit_Iio_union_Ioo_ge hv0 (by linarith : (0 : ℝ) ≤ r) hr1
  rw [div_lt_iff₀ (pow_pos h1r 2)] at hrT
  set K := exp (-v ^ 2 / 2) / (2 * π * √2) with hK
  set c := (1 - v ^ 2) / (8 * (1 + v ^ 2)) with hc
  set A := {x : EuclideanSpace ℝ (Fin 1) | x 0 < -v ∨ (0 < x 0 ∧ x 0 < v)} with hA
  set s := √(1 - r) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h1r
  have hs2 : s ^ 2 = 1 - r := Real.sq_sqrt h1r.le
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have hs3 : s ^ 3 = (1 - r) * s := by rw [← hs2]; ring
  have hs4 : (1 - r) ^ 2 ≤ s ^ 3 := by
    calc (1 - r) ^ 2 = s ^ 3 * s := by rw [← hs2]; ring
      _ ≤ s ^ 3 * 1 := mul_le_mul_of_nonneg_left hs1 (by positivity)
      _ = s ^ 3 := mul_one _
  have hKc : K * c / 12 * (1 - r) ^ 2 ≤ K * c / 12 * s ^ 3 :=
    mul_le_mul_of_nonneg_left hs4 (by positivity)
  rw [hs3] at hGr hKc
  have hlow : (4 * K + K * c * (1 - r)) * s ≤
      noiseStability r (halfSpace e₀ 0) - noiseStability r A := by
    linarith
  set B := 4 * K + K * c * (1 - r) with hB
  have hM : Tendsto (fun ρ : ℝ ↦ exp (-v ^ 2 / 2) / (2 * π * √(1 + ρ)) * 4) (𝓝[<] 1)
      (𝓝 (K * 4)) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ 2 * π * √(1 + ρ)) (𝓝 1) (𝓝 (2 * π * √(1 + 1))) :=
      (by fun_prop : Continuous fun ρ : ℝ ↦ 2 * π * √(1 + ρ)).tendsto 1
    rw [one_add_one_eq_two] at h1
    have h2 := ((tendsto_const_nhds (x := exp (-v ^ 2 / 2))).div h1
      (by positivity)).mul_const 4
    exact h2.mono_left nhdsWithin_le_nhds
  have hKB : K * 4 < B := by
    have : 0 < K * c * (1 - r) := mul_pos (mul_pos hK0 hc0) h1r
    rw [hB]
    linarith
  obtain ⟨ρ, hρM, hρ0, hρ1⟩ := ((hM.eventually (gt_mem_nhds hKB)).and
    (eventually_mem_set.2 (Ioo_mem_nhdsLT hr1))).exists
  refine ⟨r, ρ, by linarith, hρ0, hρ1, ?_⟩
  have hρ0' : 0 ≤ ρ := by linarith
  have hGρ := one_sub_normalCdf_sub_noiseStability_le v hρ0' hρ1
  have hDρ := deficit_Iio_union_Ioo_le hv0 hρ0' hρ1
  have hsρ : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  have hMρ : exp (-v ^ 2 / 2) / (2 * π * √(1 + ρ)) * 4 < B := hρM
  have hD1 : noiseStability ρ (halfSpace e₀ 0) - noiseStability ρ A ≤
      exp (-v ^ 2 / 2) / (2 * π * √(1 + ρ)) * 4 * √(1 - ρ) := by
    linarith
  have k1 := mul_le_mul_of_nonneg_left hD1 hs0.le
  have k2 : s * (exp (-v ^ 2 / 2) / (2 * π * √(1 + ρ)) * 4 * √(1 - ρ)) <
      s * (B * √(1 - ρ)) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hMρ hsρ) hs0
  have k3 := mul_le_mul_of_nonneg_right hlow hsρ.le
  linarith

end B0130

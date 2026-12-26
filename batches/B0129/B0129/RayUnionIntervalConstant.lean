module

public import B0129.RayUnionIntervalExpansion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0129

open MeasureTheory Real Set Filter Topology
open B0070

theorem tendsto_rayUnionInterval_ratio {t : ℝ} (ht : 0 < t) :
    Tendsto (fun w ↦ (noiseStability (1 - w)
        (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
        noiseStability (1 - w) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
          √w) (𝓝[>] 0) (𝓝 (√2 * exp (-t ^ 2 / 2) / π)) := by
  set L := √2 * exp (-t ^ 2 / 2) / π
  set K := 2 / 5 * ((2 * t ^ 2 + 1 / 2 + (t ^ 2 + 1 / 2) ^ 2) / (2 * π) + 32 / (π * t ^ 4))
  have hb : Tendsto (fun w : ℝ ↦ |L * (1 - t ^ 2) / 12| * w + K * w ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun w : ℝ ↦ |L * (1 - t ^ 2) / 12| * w + K * w ^ 2) (𝓝 0)
        (𝓝 (|L * (1 - t ^ 2) / 12| * 0 + K * 0 ^ 2)) := by
      exact ((continuous_const.mul continuous_id).add
        (continuous_const.mul (continuous_pow 2))).tendsto 0
    rw [mul_zero, zero_pow two_ne_zero, mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with w hw
  have h := rayUnionInterval_expansion ht hw.1 hw.2.le
  rw [Real.norm_eq_abs]
  have e : |L * (1 - t ^ 2) * w / 12| = |L * (1 - t ^ 2) / 12| * w := by
    rw [show L * (1 - t ^ 2) * w / 12 = L * (1 - t ^ 2) / 12 * w by ring, abs_mul,
      abs_of_pos hw.1]
  have := abs_sub_le (((noiseStability (1 - w)
      (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
      noiseStability (1 - w) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
        √w) - L) (L * (1 - t ^ 2) * w / 12) 0
  rw [sub_zero, sub_zero] at this
  have h2 : |(noiseStability (1 - w)
      (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
      noiseStability (1 - w) {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}) /
        √w - L - L * (1 - t ^ 2) * w / 12| ≤ K * w ^ 2 := h
  linarith

theorem exp_ten_ge : 2.718 ^ 10 ≤ exp 10 := by
  have h := Real.exp_one_gt_d9
  rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith) 10

theorem rayUnionInterval_numerical_bound :
    2 / 5 * ((2 * (7 / 10 : ℝ) ^ 2 + 1 / 2 + ((7 / 10) ^ 2 + 1 / 2) ^ 2) / (2 * π)) *
        (3 / 250) ^ 2 + 4 / π * exp (-((7 / 10) ^ 2 / (4 * (3 / 250)))) <
      √2 * exp (-(7 / 10) ^ 2 / 2) / π * (1 - (7 / 10) ^ 2) * (3 / 250) / 12 -
        (2 ^ 12)⁻¹ * (√2 * exp (-(7 / 10) ^ 2 / 2) / π) := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hpi := pi_pos
  have hs2 : 1.414 ≤ √2 := by
    rw [show (1.414 : ℝ) = √(1.414 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have he1 : 0.755 ≤ exp (-(7 / 10 : ℝ) ^ 2 / 2) := by
    have := add_one_le_exp (-(7 / 10 : ℝ) ^ 2 / 2)
    norm_num at this ⊢
    linarith
  have he2 : exp (-((7 / 10 : ℝ) ^ 2 / (4 * (3 / 250)))) ≤ 1 / (2.718 ^ 10 * 1.2) := by
    have h10 := exp_ten_ge
    have h02 : (1.2 : ℝ) ≤ exp 0.2 := by
      have := add_one_le_exp (0.2 : ℝ)
      linarith
    have hsplit : exp ((7 / 10 : ℝ) ^ 2 / (4 * (3 / 250))) ≥ exp 10 * exp 0.2 := by
      rw [← exp_add]
      exact exp_le_exp.2 (by norm_num)
    rw [exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc (2.718 : ℝ) ^ 10 * 1.2 ≤ exp 10 * exp 0.2 :=
          mul_le_mul h10 h02 (by norm_num) (exp_pos _).le
      _ ≤ _ := hsplit
  have hL : 1.414 * 0.755 / 3.15 ≤ √2 * exp (-(7 / 10 : ℝ) ^ 2 / 2) / π := by
    rw [div_le_div_iff₀ (by norm_num) hpi]
    have := mul_le_mul hs2 he1 (by norm_num) (Real.sqrt_nonneg 2)
    nlinarith
  have hC : 2 / 5 * ((2 * (7 / 10 : ℝ) ^ 2 + 1 / 2 + ((7 / 10) ^ 2 + 1 / 2) ^ 2) / (2 * π)) *
      (3 / 250) ^ 2 ≤ 2 / 5 * (2.4601 / 6.28) * (3 / 250) ^ 2 := by
    have : (2 * (7 / 10 : ℝ) ^ 2 + 1 / 2 + ((7 / 10) ^ 2 + 1 / 2) ^ 2) / (2 * π) ≤
        2.4601 / 6.28 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    nlinarith
  have hE : 4 / π * exp (-((7 / 10 : ℝ) ^ 2 / (4 * (3 / 250)))) ≤
      4 / 3.14 * (1 / (2.718 ^ 10 * 1.2)) := by
    have h1 : 4 / π ≤ 4 / 3.14 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi1.le
    exact mul_le_mul h1 he2 (exp_pos _).le (by norm_num)
  have key : 2 / 5 * (2.4601 / 6.28) * (3 / 250 : ℝ) ^ 2 + 4 / 3.14 * (1 / (2.718 ^ 10 * 1.2)) <
      (1.414 * 0.755 / 3.15) * ((1 - (7 / 10) ^ 2) * (3 / 250) / 12 - (2 ^ 12)⁻¹) := by
    norm_num
  have hpos : (0 : ℝ) < (1 - (7 / 10) ^ 2) * (3 / 250) / 12 - (2 ^ 12)⁻¹ := by norm_num
  have := mul_le_mul_of_nonneg_right hL hpos.le
  have e : √2 * exp (-(7 / 10 : ℝ) ^ 2 / 2) / π * (1 - (7 / 10) ^ 2) * (3 / 250) / 12 -
      (2 ^ 12)⁻¹ * (√2 * exp (-(7 / 10) ^ 2 / 2) / π) =
      √2 * exp (-(7 / 10 : ℝ) ^ 2 / 2) / π *
        ((1 - (7 / 10) ^ 2) * (3 / 250) / 12 - (2 ^ 12)⁻¹) := by ring
  rw [e]
  linarith

theorem rayUnionInterval_constant_ge (C : ℝ)
    (hC : ∀ (B : Set (EuclideanSpace ℝ (Fin 1))) (r ρ : ℝ), MeasurableSet B →
      (γ[1]).real B = 1 / 2 → 0 ≤ r → r ≤ ρ → ρ < 1 →
      √(1 - ρ) * (noiseStability r (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) -
          noiseStability r B) ≤
        C * √(1 - r) * (noiseStability ρ
          (halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) - noiseStability ρ B)) :
    1 + (2 ^ 12)⁻¹ ≤ C := by
  have hnum := rayUnionInterval_numerical_bound
  set t : ℝ := 7 / 10
  set w : ℝ := 3 / 250
  have ht : 0 < t := by norm_num
  have hw0 : 0 < w := by norm_num
  have hw1 : w ≤ 1 := by norm_num
  set A := {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ -t ∨ (0 ≤ x 0 ∧ x 0 < t)}
  set H := halfSpace (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
  set N : ℝ → ℝ := fun w ↦ (noiseStability (1 - w) H - noiseStability (1 - w) A) / √w with hN
  set L := √2 * exp (-t ^ 2 / 2) / π
  have hLpos : 0 < L := by positivity
  have hlim : Tendsto (fun w' ↦ C * N w') (𝓝[>] 0) (𝓝 (C * L)) :=
    (tendsto_rayUnionInterval_ratio ht).const_mul C
  have hev : ∀ᶠ w' in 𝓝[>] 0, N w ≤ C * N w' := by
    filter_upwards [Ioo_mem_nhdsGT hw0] with w' hw'
    have h := hC A (1 - w) (1 - w') (measurableSet_rayUnionInterval t)
      (stdGaussian_real_rayUnionInterval ht) (by linarith) (by linarith [hw'.2])
      (by linarith [hw'.1])
    rw [show 1 - (1 - w') = w' by ring, show 1 - (1 - w) = w by ring] at h
    have hs := Real.sqrt_pos.2 hw0
    have hs' := Real.sqrt_pos.2 hw'.1
    simp only [hN]
    set Dr := noiseStability (1 - w) H - noiseStability (1 - w) A
    set Dρ := noiseStability (1 - w') H - noiseStability (1 - w') A
    rw [div_le_iff₀ hs, show C * (Dρ / √w') * √w = C * √w * Dρ / √w' by ring,
      le_div_iff₀ hs']
    linarith
  have hupper : N w ≤ C * L := ge_of_tendsto hlim hev
  have hlower := rayUnionInterval_lower_bound ht hw0 hw1
  rw [show √2 * exp (-t ^ 2 / 2) / π = L from rfl] at hlower
  have h1 : (1 + (2 ^ 12)⁻¹) * L < N w := by
    simp only [hN]
    have : (1 + (2 ^ 12)⁻¹) * L = L - (2 ^ 12)⁻¹ * L + 2 * (2 ^ 12)⁻¹ * L := by ring
    linarith
  by_contra hcon
  have h2 : C * L < (1 + (2 ^ 12)⁻¹) * L := mul_lt_mul_of_pos_right (not_le.1 hcon) hLpos
  linarith

end B0129

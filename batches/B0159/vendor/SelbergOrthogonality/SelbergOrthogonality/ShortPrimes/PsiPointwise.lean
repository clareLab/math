module

public import Mathlib.NumberTheory.Harmonic.Bounds
public import SelbergOrthogonality.ShortPrimes.MeanSquareOfDecomp

@[expose] public section

noncomputable section
open Complex Set Finset MeasureTheory
open scoped Classical

namespace Selberg.ShortPrimes

private theorem log_ge_one {X : ℝ} (hX : 4 ≤ X) : 1 ≤ Real.log X := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private theorem log_height_le {X u : ℝ} (hX : 4 ≤ X) (hu : 0 < u)
    (huX : u ≤ X ^ 2 + 3) : Real.log u ≤ 3 * Real.log X := by
  have h1 : X ^ 2 + 3 ≤ 2 * X ^ 2 := by nlinarith
  have h2 : 2 * X ^ 2 ≤ X ^ 3 := by
    calc 2 * X ^ 2 ≤ X * X ^ 2 := by gcongr; linarith
      _ = X ^ 3 := by ring
  calc Real.log u ≤ Real.log (X ^ 3) := Real.log_le_log hu (huX.trans (h1.trans h2))
    _ = 3 * Real.log X := by rw [Real.log_pow]; norm_num

private theorem inverse_zeroSum_le {X T N : ℝ} {W : Multiset ℂ}
    (hX : 4 ≤ X) (hT0 : 0 ≤ T) (hTX : T ≤ X ^ 2 + 1)
    (hW : ∀ ρ ∈ W, |ρ.im| ≤ T)
    (hN : ∀ τ : ℝ, ((W.filter fun ρ => |ρ.im - τ| ≤ 1 / 2).card : ℝ) ≤ N)
    (hre : ∀ ρ ∈ W, ρ.re = 1 / 2) :
    (W.map fun ρ => 1 / ‖ρ‖).sum ≤ 32 * N * Real.log X := by
  let n := ⌊T + 1⌋₊ + 1
  let β : ℕ → ℝ := fun k => if k < n then 4 / ((k : ℝ) + 1) else 0
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hnX : (n : ℝ) ≤ X ^ 2 + 3 := by
    have hf := Nat.floor_le (by linarith : 0 ≤ T + 1)
    dsimp [n]
    push_cast
    linarith
  have hlogn := log_height_le hX hn hnX
  have hβ0 (k : ℕ) : 0 ≤ β k := by
    dsimp [β]
    split_ifs <;> positivity
  have hβsum (j : ℕ) : ∑ k ∈ range j, β k ≤ 16 * Real.log X := by
    calc
      ∑ k ∈ range j, β k = ∑ k ∈ (range j).filter (fun k => k < n), 4 / ((k : ℝ) + 1) := by
        rw [sum_filter]
      _ ≤ ∑ k ∈ range n, 4 / ((k : ℝ) + 1) :=
        sum_le_sum_of_subset_of_nonneg
          (fun k hk => mem_range.mpr (mem_filter.mp hk).2) (fun k _ _ => by positivity)
      _ = 4 * (harmonic n : ℝ) := by
        simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
          mul_sum, div_eq_mul_inv]
      _ ≤ 4 * (1 + Real.log n) := by gcongr; exact harmonic_le_one_add_log n
      _ ≤ 16 * Real.log X := by linarith [log_ge_one hX]
  have hbound := multiset_sum_le_window hN 0 hβ0 (φ := fun ρ => 1 / ‖ρ‖)
    (fun ρ hρ => ?_) hβsum
  · linarith
  · simp only [sub_zero]
    have hr := abs_sub_round ρ.im
    have hk := natAbs_round_cast ρ.im
    let k := (round ρ.im).natAbs
    have hk' : (k : ℝ) ≤ |ρ.im| + 1 / 2 := by
      rw [show (k : ℝ) = |((round ρ.im : ℤ) : ℝ)| from hk]
      have hh := abs_sub_abs_le_abs_sub ((round ρ.im : ℤ) : ℝ) ρ.im
      rw [abs_sub_comm] at hr
      linarith
    have hkn : k < n := by
      have hf := Nat.lt_floor_add_one (T + 1)
      have hkt := hW ρ hρ
      have hklt : (k : ℝ) < (n : ℝ) := by
        dsimp [n]
        push_cast
        linarith
      exact_mod_cast hklt
    have hm : (1 / 2 : ℝ) ≤ ‖ρ‖ := by
      have := Complex.abs_re_le_norm ρ
      rwa [hre ρ hρ, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
    have hmi := Complex.abs_im_le_norm ρ
    change 1 / ‖ρ‖ ≤ β k
    rw [show β k = 4 / ((k : ℝ) + 1) from ite_eq_left hkn]
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith

private theorem integral_inv_add_abs {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, (1 + |t|)⁻¹) = 2 * Real.log (T + 1) := by
  have hc : Continuous fun t : ℝ => (1 + |t|)⁻¹ :=
    (continuous_const.add continuous_abs).inv₀ fun t =>
      ne_of_gt (show 0 < (1 : ℝ) + |t| by linarith [abs_nonneg t])
  have hright : (∫ t in 0..T, (1 + |t|)⁻¹) = Real.log (T + 1) := by
    calc
      (∫ t in 0..T, (1 + |t|)⁻¹) = ∫ t in 0..T, (t + 1)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hT] at ht
        change (1 + |t|)⁻¹ = (t + 1)⁻¹
        rw [abs_of_nonneg ht.1, add_comm]
      _ = ∫ t in 1..T + 1, t⁻¹ := by rw [intervalIntegral.integral_comp_add_right]; simp
      _ = Real.log (T + 1) := by rw [integral_inv_of_pos (by norm_num) (by positivity), div_one]
  have hleft : (∫ t in -T..0, (1 + |t|)⁻¹) = (∫ t in 0..T, (1 + |t|)⁻¹) := by
    simpa only [abs_neg, neg_zero] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := T) (fun t : ℝ => (1 + |t|)⁻¹)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-T) 0)
    (hc.intervalIntegrable 0 T), hleft, hright]
  ring

private theorem quarter_integral_le {X C T : ℝ} {g : ℝ → ℂ}
    (hX : 4 ≤ X) (hC : 0 ≤ C) (hT : 0 ≤ T) (hTX : T ≤ X ^ 2 + 1)
    (hgc : Continuous g)
    (hg : ∀ t ∈ Icc (-T) T, ‖g t‖ ≤ C * Real.log X / ‖((1 / 4 : ℝ) : ℂ) + t * I‖) :
    ‖∫ t in -T..T, g t * (X : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)‖ ≤
      30 * C * √X * Real.log X ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hl0 : 0 ≤ Real.log X := by linarith [log_ge_one hX]
  have hcont : Continuous fun t : ℝ => g t * (X : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I) :=
    hgc.mul (Continuous.const_cpow (continuous_const.add (continuous_ofReal.mul continuous_const))
      (Or.inl (ofReal_ne_zero.mpr hX0.ne')))
  have hmaj : Continuous fun t : ℝ => (5 * C * Real.log X * √X) * (1 + |t|)⁻¹ :=
    continuous_const.mul ((continuous_const.add continuous_abs).inv₀ fun t =>
      ne_of_gt (show 0 < (1 : ℝ) + |t| by linarith [abs_nonneg t]))
  have hTT : -T ≤ T := by linarith
  calc
    ‖∫ t in -T..T, g t * (X : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)‖
      ≤ ∫ t in -T..T, ‖g t * (X : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hTT
    _ ≤ ∫ t in -T..T, (5 * C * Real.log X * √X) * (1 + |t|)⁻¹ := by
      refine intervalIntegral.integral_mono_on hTT (hcont.norm.intervalIntegrable _ _)
        (hmaj.intervalIntegrable _ _) fun t ht => ?_
      let s : ℂ := ((1 / 4 : ℝ) : ℂ) + t * I
      have hsn : 0 < ‖s‖ := norm_quarter_pos t
      have hs1 : (1 / 4 : ℝ) ≤ ‖s‖ := by
        simpa [s] using Complex.abs_re_le_norm s
      have hs2 : |t| ≤ ‖s‖ := abs_le_norm_quarter t
      have hs3 : 1 + |t| ≤ 5 * ‖s‖ := by linarith
      have hg' : ‖g t‖ ≤ 5 * C * Real.log X / (1 + |t|) := by
        refine (hg t ht).trans ?_
        change C * Real.log X / ‖s‖ ≤ _
        rw [div_le_div_iff₀ hsn (by positivity)]
        calc C * Real.log X * (1 + |t|) ≤ C * Real.log X * (5 * ‖s‖) :=
              mul_le_mul_of_nonneg_left hs3 (by positivity)
          _ = 5 * C * Real.log X * ‖s‖ := by ring
      have hp : ‖(X : ℂ) ^ s‖ ≤ √X := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0, Real.sqrt_eq_rpow]
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        norm_num [s]
      rw [norm_mul]
      change ‖g t‖ * ‖(X : ℂ) ^ s‖ ≤ _
      calc ‖g t‖ * ‖(X : ℂ) ^ s‖ ≤ (5 * C * Real.log X / (1 + |t|)) * √X :=
            mul_le_mul hg' hp (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = (5 * C * Real.log X * √X) * (2 * Real.log (T + 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_add_abs hT]
    _ ≤ (5 * C * Real.log X * √X) * (2 * (3 * Real.log X)) := by
      gcongr
      exact log_height_le hX (by positivity) (by linarith)
    _ = _ := by ring

theorem psi_bound_of_decomposition (hd : DecompData 1 2) :
    ∃ A : ℝ, ∀ y : ℝ, 0 ≤ y → |errPsi y| ≤ A * (√y * Real.log (y + 2) ^ 2 + 1) := by
  obtain ⟨X₀, C, hC, hdec⟩ := hd
  let X₁ := max X₀ 4
  let B := Chebyshev.psi X₁ + X₁
  let K := 32 * C ^ 2 + 31 * C
  have hK : 0 ≤ K := by positivity
  refine ⟨max B K, fun y hy => ?_⟩
  have hb : 1 ≤ √y * Real.log (y + 2) ^ 2 + 1 := by
    linarith only [show 0 ≤ √y * Real.log (y + 2) ^ 2 by positivity]
  by_cases hsmall : y ≤ X₁
  · have hB := abs_errPsi_le (y := y) (R := X₁) (by rwa [abs_of_nonneg hy])
    have hA0 : 0 ≤ max B K := hK.trans (le_max_right _ _)
    calc |errPsi y| ≤ B := hB
      _ ≤ max B K := le_max_left _ _
      _ ≤ max B K * (√y * Real.log (y + 2) ^ 2 + 1) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hb hA0
  have hy4 : 4 ≤ y := (le_max_right X₀ 4).trans (le_of_not_ge hsmall)
  have hy₀ : 0 < y := by linarith
  have hl1 := log_ge_one hy4
  have hl0 : 0 ≤ Real.log y := by linarith
  obtain ⟨W, m, g, R, T, hT, hTY, hW, hN, hre, hm, hgc, hg, hR, hdecY⟩ :=
    hdec y ((le_max_left X₀ 4).trans (le_of_not_ge hsmall))
  have hY : y ∈ Icc (1 * y) (2 * y) := by constructor <;> linarith
  have hs := inverse_zeroSum_le hy4 hT hTY hW hN hre
  have hsum : ‖(W.map fun ρ => m ρ * (y : ℂ) ^ ρ).sum‖ ≤ 32 * C ^ 2 * √y * Real.log y ^ 2 := by
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    calc
      _ ≤ (W.map fun ρ => C * √y * (1 / ‖ρ‖)).sum := by
        refine Multiset.sum_map_le_sum_map _ _ fun ρ hρ => ?_
        simp only [Function.comp_apply, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy₀,
          hre ρ hρ, ← Real.sqrt_eq_rpow]
        calc ‖m ρ‖ * √y ≤ (C / ‖ρ‖) * √y :=
              mul_le_mul_of_nonneg_right (hm ρ hρ) (Real.sqrt_nonneg y)
          _ = _ := by ring
      _ = C * √y * (W.map fun ρ => 1 / ‖ρ‖).sum := by rw [Multiset.sum_map_mul_left]
      _ ≤ C * √y * (32 * (C * Real.log y) * Real.log y) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 32 * C ^ 2 * √y * Real.log y ^ 2 := by ring
  have hg' := quarter_integral_le hy4 hC hT hTY hgc hg
  have hr' : ‖R y‖ ≤ C * √y * Real.log y ^ 2 := by
    refine (hR y hY).trans ?_
    have hsy : 1 ≤ √y := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hlog : Real.log y ≤ Real.log y ^ 2 := by nlinarith
    calc C * Real.log y ≤ C * Real.log y ^ 2 := by gcongr
      _ = C * 1 * Real.log y ^ 2 := by ring
      _ ≤ C * √y * Real.log y ^ 2 := by gcongr
  have herr : |errPsi y| ≤ K * √y * Real.log y ^ 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdecY y hY]
    have h1 := norm_add_le ((W.map fun ρ => m ρ * (y : ℂ) ^ ρ).sum +
      (∫ t in -T..T, g t * (y : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I))) (R y)
    have h2 := norm_add_le ((W.map fun ρ => m ρ * (y : ℂ) ^ ρ).sum)
      (∫ t in -T..T, g t * (y : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + t * I))
    dsimp [K]
    nlinarith [hsum, hg', hr']
  calc |errPsi y| ≤ K * √y * Real.log y ^ 2 := herr
     _ ≤ K * (√y * Real.log (y + 2) ^ 2 + 1) := by
        have hlog := Real.log_le_log hy₀ (by linarith : y ≤ y + 2)
        have hsq := pow_le_pow_left₀ hl0 hlog 2
        have hmul := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg y)
        nlinarith [mul_le_mul_of_nonneg_left hmul hK]
     _ ≤ max B K * (√y * Real.log (y + 2) ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Selberg.ShortPrimes

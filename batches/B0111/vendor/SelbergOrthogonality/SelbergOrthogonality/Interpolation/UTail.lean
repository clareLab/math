module

public import SelbergOrthogonality.Interpolation.UDyadic

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical ENNReal

namespace Selberg.Interpolation

def geom4 : ℝ := ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (-(4 / 1000) : ℝ)

theorem geom4_summable : Summable fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(4 / 1000) : ℝ) := by
  have e : (fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(4 / 1000) : ℝ)) =
      fun j : ℕ => ((2 : ℝ) ^ (-(4 / 1000) : ℝ)) ^ j := by
    funext j
    rw [← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num), mul_comm]
  rw [e]
  exact summable_geometric_of_lt_one (by positivity)
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

theorem geom4_nonneg : 0 ≤ geom4 := tsum_nonneg fun j => by positivity

theorem lint_scale {g : ℝ → ℝ≥0∞} (hg : Measurable g) {m : ℝ} (hm : 0 < m) (L : ℝ) :
    ∫⁻ x in Ici L, g (m * x) = ENNReal.ofReal (1 / m) * ∫⁻ y in Ici (m * L), g y := by
  have h1 : (fun x => (Ici L).indicator (fun x => g (m * x)) x) =
      fun x => (Ici (m * L)).indicator g (m * x) := by
    funext x
    by_cases hx : L ≤ x
    · rw [indicator_of_mem (show x ∈ Ici L from hx),
        indicator_of_mem (show m * x ∈ Ici (m * L) from mul_le_mul_of_nonneg_left hx hm.le)]
    · rw [indicator_of_notMem (show x ∉ Ici L from hx),
        indicator_of_notMem (show m * x ∉ Ici (m * L) from fun h => hx (le_of_mul_le_mul_left h hm))]
  rw [← lintegral_indicator measurableSet_Ici, h1,
    ← lintegral_map (hg.indicator measurableSet_Ici) (measurable_const_mul m),
    Real.map_volume_mul_left hm.ne', lintegral_smul_measure, lintegral_indicator measurableSet_Ici,
    abs_of_pos (inv_pos.mpr hm), one_div, smul_eq_mul]

namespace Data

variable (D : Data)

theorem scale_spec (hL : 1 ≤ D.L) {x : ℝ} (hx : (D.L : ℝ) ≤ x) :
    D.bigP (D.scale x) ≤ x ∧ x < 2 * D.bigP (D.scale x) := by
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hL
  set a := D.scale x
  have hxL : 1 ≤ x / D.L := by rw [le_div_iff₀ hL0]; linarith
  have hlog : 0 ≤ logb 2 (x / D.L) := logb_nonneg one_lt_two hxL
  have h1 : (a : ℝ) ≤ logb 2 (x / D.L) := Nat.floor_le hlog
  have h2 : logb 2 (x / D.L) < a + 1 := Nat.lt_floor_add_one _
  have hx0 : 0 < x / D.L := by linarith
  have e1 : (2 : ℝ) ^ a ≤ x / D.L := by
    rw [← rpow_natCast]
    exact (Real.le_logb_iff_rpow_le one_lt_two hx0).mp h1
  have e2 : x / D.L < (2 : ℝ) ^ (a + 1) := by
    rw [← rpow_natCast]
    push_cast
    exact (Real.logb_lt_iff_lt_rpow one_lt_two hx0).mp h2
  unfold bigP
  constructor
  · rw [le_div_iff₀ hL0] at e1; linarith
  · rw [div_lt_iff₀ hL0, pow_succ] at e2; linarith

theorem bigP_add (a k : ℕ) : D.bigP (a + k) = 2 ^ k * D.bigP a := by
  unfold bigP
  rw [pow_add]
  ring

theorem tail_E {h : ℝ → ℂ} {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) (hL : 1 ≤ D.L)
    (hdy : ∀ a : ℕ, ∫⁻ y in Ico (D.bigP a) (2 * D.bigP a), ‖h y‖ₑ ≤
      ENNReal.ofReal (K * D.bigP a ^ (-(4 / 1000) : ℝ) * T)) (a₀ : ℕ) :
    ∫⁻ y in Ici (D.bigP a₀), ‖h y‖ₑ ≤
      ENNReal.ofReal (K * geom4 * D.bigP a₀ ^ (-(4 / 1000) : ℝ) * T) := by
  have hP0 : 0 < D.bigP a₀ := lt_of_lt_of_le (by exact_mod_cast hL) (D.bigP_ge hL a₀)
  have hsub : Ici (D.bigP a₀) ⊆ ⋃ k : ℕ, Ico (D.bigP (a₀ + k)) (2 * D.bigP (a₀ + k)) := by
    intro y hy
    have hyL : (D.L : ℝ) ≤ y := (D.bigP_ge hL a₀).trans hy
    obtain ⟨s1, s2⟩ := D.scale_spec hL hyL
    have hge : a₀ ≤ D.scale y := by
      by_contra hlt
      push Not at hlt
      have : 2 * D.bigP (D.scale y) ≤ D.bigP a₀ := by
        have e := D.bigP_add (D.scale y) (a₀ - D.scale y)
        rw [Nat.add_sub_cancel' hlt.le] at e
        rw [e]
        have hk : 1 ≤ a₀ - D.scale y := by omega
        have : (2 : ℝ) ≤ 2 ^ (a₀ - D.scale y) := by
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (a₀ - D.scale y) := pow_le_pow_right₀ (by norm_num) hk
        have : 0 < D.bigP (D.scale y) := lt_of_lt_of_le (by exact_mod_cast hL) (D.bigP_ge hL _)
        nlinarith
      have := hy.out
      linarith
    refine mem_iUnion.mpr ⟨D.scale y - a₀, ?_⟩
    rw [Nat.add_sub_cancel' hge]
    exact ⟨s1, s2⟩
  have hterm : ∀ k : ℕ, ENNReal.ofReal (K * D.bigP (a₀ + k) ^ (-(4 / 1000) : ℝ) * T) =
      ENNReal.ofReal (K * D.bigP a₀ ^ (-(4 / 1000) : ℝ) * T * ((2 : ℝ) ^ k) ^ (-(4 / 1000) : ℝ)) := by
    intro k
    rw [D.bigP_add, mul_rpow (by positivity) hP0.le]
    ring_nf
  have hs := geom4_summable.mul_left (K * D.bigP a₀ ^ (-(4 / 1000) : ℝ) * T)
  calc ∫⁻ y in Ici (D.bigP a₀), ‖h y‖ₑ
      ≤ ∫⁻ y in ⋃ k : ℕ, Ico (D.bigP (a₀ + k)) (2 * D.bigP (a₀ + k)), ‖h y‖ₑ := lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ y in Ico (D.bigP (a₀ + k)) (2 * D.bigP (a₀ + k)), ‖h y‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (K * D.bigP (a₀ + k) ^ (-(4 / 1000) : ℝ) * T) :=
        ENNReal.tsum_le_tsum fun k => hdy (a₀ + k)
    _ = ∑' k : ℕ, ENNReal.ofReal (K * D.bigP a₀ ^ (-(4 / 1000) : ℝ) * T * ((2 : ℝ) ^ k) ^ (-(4 / 1000) : ℝ)) := by
        simp_rw [hterm]
    _ = ENNReal.ofReal (∑' k : ℕ, K * D.bigP a₀ ^ (-(4 / 1000) : ℝ) * T * ((2 : ℝ) ^ k) ^ (-(4 / 1000) : ℝ)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs).symm
    _ = ENNReal.ofReal (K * geom4 * D.bigP a₀ ^ (-(4 / 1000) : ℝ) * T) := by
        rw [tsum_mul_left]
        unfold geom4
        ring_nf

theorem tail_m {h : ℝ → ℂ} {K T : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T) (hL : 1 ≤ D.L)
    (hdy : ∀ a : ℕ, ∫⁻ y in Ico (D.bigP a) (2 * D.bigP a), ‖h y‖ₑ ≤
      ENNReal.ofReal (K * D.bigP a ^ (-(4 / 1000) : ℝ) * T)) {m : ℕ} (hm : 1 ≤ m) :
    ∫⁻ y in Ici ((m : ℝ) * D.L), ‖h y‖ₑ ≤
      ENNReal.ofReal (2 * K * geom4 * ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ) * T) := by
  set a₀ := Nat.log 2 m
  have hpow : 2 ^ a₀ ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hlt : m < 2 ^ (a₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hL
  have hP : D.bigP a₀ ≤ (m : ℝ) * D.L := by
    unfold bigP
    have : ((2 ^ a₀ : ℕ) : ℝ) ≤ m := by exact_mod_cast hpow
    push_cast at this
    nlinarith
  have hP2 : (m : ℝ) * D.L ≤ 2 * D.bigP a₀ := by
    unfold bigP
    have : (m : ℝ) ≤ ((2 ^ (a₀ + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
    push_cast at this
    rw [pow_succ] at this
    nlinarith
  have hP0 : 0 < D.bigP a₀ := lt_of_lt_of_le hL0 (D.bigP_ge hL a₀)
  refine (lintegral_mono_set (Set.Ici_subset_Ici.mpr hP)).trans ((D.tail_E hK hT hL hdy a₀).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have h1 : D.bigP a₀ ^ (-(4 / 1000) : ℝ) ≤ ((m : ℝ) * D.L / 2) ^ (-(4 / 1000) : ℝ) :=
    rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : ((m : ℝ) * D.L / 2) ^ (-(4 / 1000) : ℝ) ≤ 2 * ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ) := by
    rw [div_rpow (by positivity) (by norm_num)]
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (-(4 / 1000) : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ (-(4 / 1000) : ℝ) := by
      rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) by norm_num]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have hq : 0 ≤ ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ) := by positivity
    nlinarith
  have hc : 0 ≤ K * geom4 := mul_nonneg hK geom4_nonneg
  calc K * geom4 * D.bigP a₀ ^ (-(4 / 1000) : ℝ) * T
      ≤ K * geom4 * (2 * ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ)) * T := by gcongr; exact h1.trans h2
    _ = 2 * K * geom4 * ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ) * T := by ring

end Data

end Selberg.Interpolation

module

public import SelbergOrthogonality.Interpolation.UTail

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical ENNReal

namespace Selberg.Interpolation

def zeta4 (η : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ (η - 1 - 4 / 1000)

theorem zeta4_summable {η : ℝ} (hη : η < 4 / 1000) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ (η - 1 - 4 / 1000) := by
  have h := Real.summable_nat_rpow.mpr (by linarith : η - 1 - 4 / 1000 < -1)
  have h2 := (summable_nat_add_iff 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using h2

theorem zeta4_nonneg (η : ℝ) : 0 ≤ zeta4 η := tsum_nonneg fun n => by positivity

theorem lint_rpow_le {s L : ℝ} (hs : -1 / 2 ≤ s) (hs0 : s ≤ 0) (hL : 1 ≤ L) :
    ∫⁻ x in Ioo 0 L, ENNReal.ofReal (x ^ s) ≤ ENNReal.ofReal (2 * L) := by
  have hL0 : 0 < L := by linarith
  have hint : IntegrableOn (fun x : ℝ => x ^ s) (Ioo 0 L) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) (by linarith : -1 < s)).1).mono_set
      Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact rpow_nonneg hx.1.le _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL0.le,
    integral_rpow (Or.inl (by linarith)), zero_rpow (by linarith), sub_zero]
  have h1 : L ^ (s + 1) ≤ L := by
    calc L ^ (s + 1) ≤ L ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = L := rpow_one L
  rw [div_le_iff₀ (by linarith)]
  nlinarith

namespace Data

variable (D : Data)

theorem high_bound {h : ℝ → ℂ} (hh : Measurable h) {K T Cb η : ℝ} (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hCb : 0 ≤ Cb) (hη : η < 4 / 1000) (hL : 1 ≤ D.L)
    (hdy : ∀ a : ℕ, ∫⁻ y in Ico (D.bigP a) (2 * D.bigP a), ‖h y‖ₑ ≤
      ENNReal.ofReal (K * D.bigP a ^ (-(4 / 1000) : ℝ) * T))
    (hb : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) :
    ∫⁻ x in Ici (D.L : ℝ), ∑' m : ℕ, ‖D.b m‖ₑ * ‖h (m * x)‖ₑ ≤
      ENNReal.ofReal (2 * Cb * K * geom4 * zeta4 η * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) * T) := by
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hL
  set c := 2 * Cb * K * geom4 * T * (D.L : ℝ) ^ (-(4 / 1000) : ℝ) with hc
  have hc0 : 0 ≤ c := by have := geom4_nonneg; positivity
  have hmeas : ∀ m : ℕ, Measurable fun x : ℝ => ‖D.b m‖ₑ * ‖h (m * x)‖ₑ := fun m =>
    ((hh.comp (measurable_const_mul (m : ℝ))).enorm).const_mul _
  rw [lintegral_tsum (fun m => (hmeas m).aemeasurable)]
  have hG : ∀ m : ℕ, ∫⁻ x in Ici (D.L : ℝ), ‖D.b m‖ₑ * ‖h (m * x)‖ₑ ≤
      if m = 0 then 0 else ENNReal.ofReal (c * (m : ℝ) ^ (η - 1 - 4 / 1000)) := by
    intro m
    rw [lintegral_const_mul _ (show Measurable fun x : ℝ => ‖h (m * x)‖ₑ from
      (hh.comp (measurable_const_mul (m : ℝ))).enorm)]
    split_ifs with hm0
    · subst hm0
      simp
    · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      have hs := lint_scale (g := fun y => ‖h y‖ₑ) hh.enorm hmr (D.L : ℝ)
      rw [hs]
      have ht := D.tail_m hK hT hL hdy hm
      have hbm : ‖D.b m‖ₑ ≤ ENNReal.ofReal (Cb * (m : ℝ) ^ η) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hb m hm)
      calc ‖D.b m‖ₑ * (ENNReal.ofReal (1 / m) * ∫⁻ y in Ici ((m : ℝ) * D.L), ‖h y‖ₑ)
          ≤ ENNReal.ofReal (Cb * (m : ℝ) ^ η) * (ENNReal.ofReal (1 / m) *
              ENNReal.ofReal (2 * K * geom4 * ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ) * T)) := by
            gcongr
        _ = ENNReal.ofReal (Cb * (m : ℝ) ^ η * (1 / m *
              (2 * K * geom4 * ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ) * T))) := by
            have := geom4_nonneg
            have hq : 0 ≤ 2 * K * geom4 * ((m : ℝ) * D.L) ^ (-(4 / 1000) : ℝ) * T := by positivity
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (c * (m : ℝ) ^ (η - 1 - 4 / 1000)) := by
            congr 1
            rw [mul_rpow hmr.le hL0.le, hc]
            have e : (m : ℝ) ^ (η - 1 - 4 / 1000) = (m : ℝ) ^ η * (1 / m) * (m : ℝ) ^ (-(4 / 1000) : ℝ) := by
              rw [one_div, ← rpow_neg_one, ← rpow_add hmr, ← rpow_add hmr]
              ring_nf
            rw [e]
            ring
  refine (ENNReal.tsum_le_tsum hG).trans ?_
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [ite_true, zero_add, Nat.add_one_ne_zero, ite_false]
  have hsum := (zeta4_summable hη).mul_left c
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (by
    simpa [Nat.cast_add, Nat.cast_one] using hsum)]
  apply ENNReal.ofReal_le_ofReal (le_of_eq _)
  push_cast
  rw [tsum_mul_left, hc]
  unfold zeta4
  ring

end Data

end Selberg.Interpolation

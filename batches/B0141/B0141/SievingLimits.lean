module

public import B0141.SieveRemainder
public import B0141.ProductLowerBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Filter
open scoped Classical Topology
noncomputable section

def siftingLimit (N : ℕ) : ℝ := (N : ℝ) ^ ((1 : ℝ) / 11)

def siftingBound (N : ℕ) : ℕ := ⌈siftingLimit N⌉₊

def lowerQuotient (N p : ℕ) : ℝ :=
  localDensity p * sieveProduct (sieveSet localDensity p) localDensity *
    (1 / selbergMass (sieveSet localDensity p) localDensity (sieveLevel N p) - 1)

theorem eventually_log_pow_le (C : ℝ) (k : ℕ) : ∀ᶠ x : ℝ in atTop, C * Real.log x ^ k ≤ x := by
  have t := Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  have pos : (0:ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [t.eventually (gt_mem_nhds pos), eventually_gt_atTop 1] with x h hx
  simp only [one_mul, add_zero] at h
  have x0 : 0 < x := by linarith
  have l0 : 0 ≤ Real.log x ^ k := pow_nonneg (Real.log_nonneg hx.le) k
  rw [div_lt_iff₀ x0, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity)] at h
  have : C * Real.log x ^ k ≤ |C| * Real.log x ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self C) l0
  nlinarith

theorem eventually_log_pow_le_rpow (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, C * Real.log N ^ k ≤ (N : ℝ) ^ a := by
  have t : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_log_pow_le (C / a ^ k) k),
    eventually_gt_atTop 0] with N h hN
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [Real.log_rpow N0, mul_pow] at h
  have : C / a ^ k * (a ^ k * Real.log N ^ k) = C * Real.log N ^ k := by
    field_simp
  linarith

theorem eventually_log_log_le {θ : ℝ} (hθ : θ < 1) :
    ∀ᶠ N : ℕ in atTop, 30 * Real.log (Real.log N) ≤ (1 - θ) * Real.log N := by
  have t : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_log_pow_le (30 / (1 - θ)) 1)] with N h
  rw [pow_one] at h
  have pos : 0 < 1 - θ := by linarith
  have e : 30 / (1 - θ) * Real.log (Real.log N) * (1 - θ) = 30 * Real.log (Real.log N) := by
    field_simp
  nlinarith

theorem tendsto_siftingLimit : Tendsto siftingLimit atTop atTop :=
  (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

theorem tendsto_siftingBound : Tendsto siftingBound atTop atTop :=
  tendsto_nat_ceil_atTop.comp tendsto_siftingLimit

theorem log_siftingLimit {N : ℕ} (hN : 0 < N) :
    Real.log (siftingLimit N) = Real.log N / 11 := by
  rw [siftingLimit, Real.log_rpow (by exact_mod_cast hN)]
  ring

theorem siftingLimit_rpow {N : ℕ} (a : ℝ) :
    siftingLimit N ^ a = (N : ℝ) ^ (a / 11) := by
  rw [siftingLimit, ← Real.rpow_mul (Nat.cast_nonneg N)]
  ring_nf

theorem eventually_sifting_bounds : ∀ᶠ N : ℕ in atTop,
    3 ≤ N ∧ 1000 ≤ Real.log N ∧ 2 ≤ siftingLimit N ∧
    siftingLimit N ≤ siftingBound N ∧ (siftingBound N : ℝ) ≤ 2 * siftingLimit N ∧
    Real.log N / 11 ≤ Real.log (siftingBound N) ∧
    Real.log (siftingBound N) ≤ Real.log N / 10 := by
  have t : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3, t.eventually (eventually_ge_atTop 1000),
    tendsto_siftingLimit.eventually (eventually_ge_atTop 2)] with N h3 hL hz
  have N0 : 0 < N := by omega
  have c1 := Nat.le_ceil (siftingLimit N)
  have c2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ siftingLimit N)
  have lz := log_siftingLimit N0
  have hb : (siftingBound N : ℝ) ≤ 2 * siftingLimit N := by
    unfold siftingBound
    linarith
  refine ⟨h3, hL, hz, c1, hb, ?_, ?_⟩
  · rw [← lz]
    exact Real.log_le_log (by linarith) c1
  · have l2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    calc Real.log (siftingBound N) ≤ Real.log (2 * siftingLimit N) :=
          Real.log_le_log (by unfold siftingBound; linarith) hb
      _ = Real.log 2 + Real.log N / 11 := by
          rw [Real.log_mul (by norm_num) (by linarith), lz]
      _ ≤ Real.log N / 10 := by linarith

theorem log_sieveLevel {N p : ℕ} (hp : 1 ≤ p) (hN : 3 ≤ N)
    (_h : (p : ℝ) * Real.log N ^ 30 < N) :
    Real.log (sieveLevel N p) =
      (Real.log N - Real.log p - 30 * Real.log (Real.log N)) / 2 := by
  have L : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have pr : (0:ℝ) < p := by exact_mod_cast hp
  have Nr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [sieveLevel, Real.log_sqrt (by positivity), Real.log_div Nr.ne' (by positivity),
    Real.log_mul pr.ne' (by positivity), Real.log_pow]
  push_cast
  ring

theorem eventually_mul_log_pow_lt : ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, (p : ℝ) < siftingLimit N →
    (p : ℝ) * Real.log N ^ 30 < N := by
  filter_upwards [eventually_sifting_bounds,
    eventually_log_pow_le_rpow 1 30 (by norm_num : (0:ℝ) < 10 / 11)] with N hb hpow p hp
  obtain ⟨h3, hL, hz, -, -, -, -⟩ := hb
  have Nr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have e : (N : ℝ) = siftingLimit N * (N : ℝ) ^ ((10:ℝ) / 11) := by
    rw [siftingLimit, ← Real.rpow_add Nr]
    norm_num
  have l30 : 0 < Real.log N ^ 30 := by
    have : 0 < Real.log N := by linarith
    positivity
  calc (p : ℝ) * Real.log N ^ 30 < siftingLimit N * Real.log N ^ 30 := by gcongr
    _ ≤ siftingLimit N * (N : ℝ) ^ ((10:ℝ) / 11) := by
        gcongr
        linarith
    _ = N := e.symm

theorem eventually_level_ratio {β v : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hv : 0 ≤ v)
    (hlt : v < (11 - β) / (2 * β)) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, 2 ≤ p → (p : ℝ) < siftingLimit N ^ β →
      1 < sieveLevel N p ∧ v ≤ Real.log (sieveLevel N p) / Real.log p := by
  set θ := (2 * v + 1) * β / 11 with hθ
  have θ1 : θ < 1 := by
    rw [hθ, div_lt_one (by norm_num)]
    rw [lt_div_iff₀ (by positivity)] at hlt
    nlinarith
  filter_upwards [eventually_log_log_le θ1, eventually_sifting_bounds,
    eventually_log_pow_le_rpow 1 30 (by norm_num : (0:ℝ) < 10 / 11)] with N hll hb hpow p hp hpz
  obtain ⟨h3, hL, hz, -, -, -, -⟩ := hb
  have N0 : 0 < N := by omega
  have Nr : (0:ℝ) < N := by exact_mod_cast N0
  have pr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have lp : 0 < Real.log p := Real.log_pos (by linarith)
  have zβ : siftingLimit N ^ β ≤ siftingLimit N := by
    calc siftingLimit N ^ β ≤ siftingLimit N ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
      _ = siftingLimit N := Real.rpow_one _
  have small : (p : ℝ) * Real.log N ^ 30 < N := by
    have e : (N : ℝ) = siftingLimit N * (N : ℝ) ^ ((10:ℝ) / 11) := by
      rw [siftingLimit, ← Real.rpow_add Nr]
      norm_num
    have l30 : 0 < Real.log N ^ 30 := by positivity
    calc (p : ℝ) * Real.log N ^ 30 < siftingLimit N * Real.log N ^ 30 := by
          gcongr
          linarith
      _ ≤ siftingLimit N * (N : ℝ) ^ ((10:ℝ) / 11) := by
          gcongr
          linarith
      _ = N := e.symm
  refine ⟨one_lt_sieveLevel (by omega) (by omega) small, ?_⟩
  rw [log_sieveLevel (by omega) h3 small, le_div_iff₀ lp]
  have lpz : Real.log p ≤ β * (Real.log N / 11) := by
    have := Real.log_le_log (by linarith) hpz.le
    rwa [Real.log_rpow (by linarith), log_siftingLimit N0] at this
  have : (2 * v + 1) * Real.log p ≤ θ * Real.log N := by
    rw [hθ]
    have : 0 ≤ 2 * v + 1 := by linarith
    nlinarith
  nlinarith

theorem eventually_level_ratio_limit {b v : ℝ} (hb : 0 < b) (hb11 : b < 11) (hv : 0 ≤ v)
    (hlt : v < (11 - b) / 2) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ, 1 ≤ p → (p : ℝ) < siftingLimit N ^ b →
      1 < sieveLevel N p ∧ v ≤ Real.log (sieveLevel N p) / Real.log (siftingLimit N) := by
  set θ := (2 * v + b) / 11 with hθ
  have θ1 : θ < 1 := by
    rw [hθ, div_lt_one (by norm_num)]
    linarith
  have a0 : (0:ℝ) < 1 - b / 11 := by
    have : b / 11 < 1 := by rw [div_lt_one (by norm_num)]; exact hb11
    linarith
  filter_upwards [eventually_log_log_le θ1, eventually_sifting_bounds,
    eventually_log_pow_le_rpow 1 30 a0] with N hll hbd hpow p hp hpz
  obtain ⟨h3, hL, hz, -, -, -, -⟩ := hbd
  have N0 : 0 < N := by omega
  have Nr : (0:ℝ) < N := by exact_mod_cast N0
  have pr : (1:ℝ) ≤ p := by exact_mod_cast hp
  have lz : 0 < Real.log (siftingLimit N) := Real.log_pos (by linarith)
  have small : (p : ℝ) * Real.log N ^ 30 < N := by
    have e : (N : ℝ) = (N : ℝ) ^ (b / 11) * (N : ℝ) ^ (1 - b / 11) := by
      rw [← Real.rpow_add Nr]
      norm_num
    have hpz' : (p : ℝ) < (N : ℝ) ^ (b / 11) := by rwa [siftingLimit_rpow] at hpz
    have l30 : 0 < Real.log N ^ 30 := by
      have : 0 < Real.log N := by linarith
      positivity
    calc (p : ℝ) * Real.log N ^ 30 < (N : ℝ) ^ (b / 11) * Real.log N ^ 30 := by gcongr
      _ ≤ (N : ℝ) ^ (b / 11) * (N : ℝ) ^ (1 - b / 11) := by
          gcongr
          linarith
      _ = N := e.symm
  refine ⟨one_lt_sieveLevel (by omega) (by omega) small, ?_⟩
  rw [log_sieveLevel hp h3 small, le_div_iff₀ lz, log_siftingLimit N0]
  have lpz : Real.log p ≤ b * (Real.log N / 11) := by
    have := Real.log_le_log (by linarith) hpz.le
    rwa [Real.log_rpow (by linarith), log_siftingLimit N0] at this
  rw [hθ] at hll
  nlinarith

end
end B0141

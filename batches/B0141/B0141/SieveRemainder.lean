module

public import B0141.SiftedSets
public import B0141.LimitFunction
public import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Filter
open scoped Classical
noncomputable section

def sieveLevel (N p : ℕ) : ℝ := Real.sqrt (N / (p * Real.log N ^ 30))

theorem sieveLevel_nonneg (N p : ℕ) : 0 ≤ sieveLevel N p := Real.sqrt_nonneg _

theorem sieveLevel_sq (N p : ℕ) : sieveLevel N p ^ 2 = N / (p * Real.log N ^ 30) :=
  Real.sq_sqrt (by positivity)

theorem one_lt_sieveLevel {N p : ℕ} (hp : 0 < p) (hN : 1 < N)
    (h : (p : ℝ) * Real.log N ^ 30 < N) : 1 < sieveLevel N p := by
  have L : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have pr : (0:ℝ) < p := by exact_mod_cast hp
  rw [sieveLevel, Real.lt_sqrt zero_le_one, one_pow, one_lt_div (by positivity)]
  exact h

theorem sieveLevel_le {N p : ℕ} (hp : 1 ≤ p) (hN : 3 ≤ N) : sieveLevel N p ≤ N := by
  have Nr : (3:ℝ) ≤ N := by exact_mod_cast hN
  have L1 : 1 ≤ Real.log N := by
    have := Real.add_one_le_exp (1:ℝ)
    have e := Real.exp_one_lt_d9
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith
  have pr : (1:ℝ) ≤ p := by exact_mod_cast hp
  have d1 : 1 ≤ (p : ℝ) * Real.log N ^ 30 := by
    have : 1 ≤ Real.log N ^ 30 := one_le_pow₀ L1
    nlinarith
  rw [sieveLevel, Real.sqrt_le_left (by linarith)]
  calc (N : ℝ) / (p * Real.log N ^ 30) ≤ N / 1 := div_le_div_of_nonneg_left (by linarith)
        zero_lt_one d1
    _ = N := div_one _
    _ ≤ N ^ 2 := by nlinarith

theorem remainder_le {N p : ℕ} (hp : 1 ≤ p) (hN : 3 ≤ N) (h1 : 1 ≤ sieveLevel N p) :
    4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2 ≤
      4 * N * (1 + Real.log N) ^ 8 / (p * Real.log N ^ 30) := by
  have l0 : 0 ≤ Real.log (sieveLevel N p) := Real.log_nonneg h1
  have l1 : Real.log (sieveLevel N p) ≤ Real.log N :=
    Real.log_le_log (by linarith) (sieveLevel_le hp hN)
  have e : 4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2 =
      4 * sieveLevel N p ^ 2 * (1 + Real.log (sieveLevel N p)) ^ 8 := by ring
  rw [e, sieveLevel_sq]
  have Nr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have pr : (0:ℝ) < p := by exact_mod_cast hp
  have L : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  calc 4 * (N / (p * Real.log N ^ 30)) * (1 + Real.log (sieveLevel N p)) ^ 8 =
        4 * N * (1 + Real.log (sieveLevel N p)) ^ 8 / (p * Real.log N ^ 30) := by ring
    _ ≤ 4 * N * (1 + Real.log N) ^ 8 / (p * Real.log N ^ 30) := by gcongr

theorem sum_inv_le_log {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (_hN : 1 ≤ N) :
    ∑ p ∈ A, (1:ℝ) / p ≤ 1 + Real.log N := by
  calc ∑ p ∈ A, (1:ℝ) / p ≤ ∑ p ∈ Icc 1 N, (1:ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => by positivity
    _ = harmonic N := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        simp [one_div]
    _ ≤ 1 + Real.log N := harmonic_le_one_add_log N

theorem sum_remainder_le {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) (hN : 3 ≤ N)
    (h1 : ∀ p ∈ A, 1 ≤ sieveLevel N p) :
    ∑ p ∈ A, 4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2 ≤
      4 * N * (1 + Real.log N) ^ 9 / Real.log N ^ 30 := by
  have L : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have c : 0 ≤ 4 * (N : ℝ) * (1 + Real.log N) ^ 8 / Real.log N ^ 30 := by positivity
  calc ∑ p ∈ A, 4 * (sieveLevel N p * (1 + Real.log (sieveLevel N p)) ^ 4) ^ 2
      ≤ ∑ p ∈ A, 4 * N * (1 + Real.log N) ^ 8 / Real.log N ^ 30 * (1 / p) := by
        refine sum_le_sum fun p hp => ?_
        have p1 : 1 ≤ p := (mem_Icc.mp (hA hp)).1
        refine (remainder_le p1 hN (h1 p hp)).trans (le_of_eq ?_)
        have : (0:ℝ) < p := by exact_mod_cast p1
        field_simp
    _ = 4 * N * (1 + Real.log N) ^ 8 / Real.log N ^ 30 * ∑ p ∈ A, (1:ℝ) / p := by rw [mul_sum]
    _ ≤ 4 * N * (1 + Real.log N) ^ 8 / Real.log N ^ 30 * (1 + Real.log N) := by
        gcongr
        exact sum_inv_le_log hA (by omega)
    _ = 4 * N * (1 + Real.log N) ^ 9 / Real.log N ^ 30 := by ring

theorem sieveProduct_pos {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) :
    0 < sieveProduct P localDensity :=
  prod_pos fun q hq => by linarith [localDensity_lt_one (hP q hq)]

theorem card_siftedMultiples_le_mass {N p : ℕ} (hp : p.Prime) {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ 0 < localDensity q) (hpP : p ∉ P) {ξ : ℝ} (hξ : 1 < ξ) :
    ((siftedMultiples N p P).card : ℝ) ≤
      N * localDensity p * sieveProduct P localDensity / selbergMass P localDensity ξ +
        4 * (ξ * (1 + Real.log ξ) ^ 4) ^ 2 := by
  have V := sieveProduct_pos fun q hq => (hP q hq).1
  have b := card_siftedMultiples_le (N := N) hp hP hpP hξ
  have e : (N : ℝ) * localDensity p / selbergSum P localDensity ξ =
      N * localDensity p * sieveProduct P localDensity / selbergMass P localDensity ξ := by
    rw [selbergMass]
    field_simp
  rw [e] at b
  exact b

theorem selbergMass_eq_one_sub {w ξ : ℝ} (hw : 1 < w) (hξ : 0 < ξ) :
    selbergMass (sieveSet localDensity ⌈w⌉₊) localDensity ξ =
      1 - massDeficit w (Real.log ξ / Real.log w) := by
  have lw := Real.log_pos hw
  have e : w ^ (Real.log ξ / Real.log w) = ξ := by
    rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ lw.ne', Real.exp_log hξ]
  rw [massDeficit, e]
  ring

theorem sum_mul_sieveProduct_Ico {a b : ℕ} (h : a ≤ b) :
    ∑ p ∈ (Ico a b).filter Nat.Prime,
        localDensity p * sieveProduct (sieveSet localDensity p) localDensity =
      sieveProduct (sieveSet localDensity a) localDensity -
        sieveProduct (sieveSet localDensity b) localDensity := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [primes_Ico_succ hab, sieveProduct_succ localDensity_nonneg]
    split_ifs with hb
    · rw [sum_insert fun m => (lt_irrefl b) (mem_Ico.mp (mem_filter.mp m).1).2, ih]
      ring
    · rw [ih]
      ring

end
end B0141

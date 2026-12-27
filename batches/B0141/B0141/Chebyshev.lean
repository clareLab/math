module

public import B0141.Interval
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset Nat Filter
open scoped Classical
noncomputable section

variable {a b m : ℕ}

def primesIoc (a b : ℕ) := primesLE b \ primesLE a

theorem mem_primesIoc {p : ℕ} : p ∈ primesIoc a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  rw [primesIoc, Finset.mem_sdiff, mem_primesLE, mem_primesLE]
  grind

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

def theta (f : ℕ → ℝ) (n : ℕ) := ∑ p ∈ primesLE n, f p*Real.log p

def iroot (m X : ℕ) := ⌊(X:ℝ)^(1/(m:ℝ))⌋₊

theorem iroot_bounds (pm : 0 < m) (X : ℕ) :
    iroot m X ^ m ≤ X ∧ X < (iroot m X + 1)^m := by
  have x : 0 ≤ (X:ℝ) := Nat.cast_nonneg _
  have y := Real.rpow_nonneg x (1/(m:ℝ))
  have eq : ((X:ℝ)^(1/(m:ℝ)))^m = X := by
    rw [← Real.rpow_mul_natCast x, div_mul_cancel₀ _ (by positivity), Real.rpow_one]
  have low := (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le y) m).trans_eq eq
  have high := eq.symm.trans_lt (pow_lt_pow_left₀ (Nat.lt_floor_add_one _) y pm.ne')
  unfold iroot
  exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩

def tailTerm (n : ℕ) := (1+Real.log n)/(n:ℝ)

theorem log_div_sq_le_tail {n : ℕ} (pos : 0 < n) :
    Real.log n/(n:ℝ)^2 ≤ 2*(tailTerm n-tailTerm (n+1)) := by
  have one : (1:ℝ) ≤ n := by exact_mod_cast pos
  have h := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (↑(n+1:ℕ):ℝ)/(n:ℝ))
  rw [Real.log_div (by positivity) (by positivity), le_sub_iff_add_le,
    le_div_iff₀ (by positivity)] at h
  have bd := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)
  unfold tailTerm
  push_cast at *
  field_simp
  linarith only [bd, Real.log_natCast_nonneg n,
    mul_le_mul_of_nonneg_right one (Real.log_natCast_nonneg n)]

theorem sum_log_div_sq_le (X : ℕ) : ∑ p ∈ primesLE X, Real.log p/(p:ℝ)^2 ≤ 2 := by
  have sub : primesLE X ⊆ Ico 1 (X+1) := by
    intro p hp
    obtain ⟨le, pr⟩ := mem_primesLE.mp hp
    exact mem_Ico.mpr ⟨pr.pos, Nat.lt_succ_iff.mpr le⟩
  apply (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => div_nonneg
    (Real.log_natCast_nonneg i) (sq_nonneg _))).trans
  apply (sum_le_sum fun i hi => log_div_sq_le_tail (mem_Ico.mp hi).1).trans
  rw [← mul_sum, sum_sub_distrib]
  have eq := sum_Ico_sub tailTerm (by omega : 1 ≤ X+1)
  rw [sum_sub_distrib] at eq
  have nn : 0 ≤ tailTerm (X+1) := div_nonneg (add_nonneg zero_le_one
    (Real.log_natCast_nonneg _)) (Nat.cast_nonneg _)
  have first : tailTerm 1 = 1 := by simp [tailTerm]
  linarith

theorem card_primes_mul_log_le :
    ∀ᶠ X : ℕ in atTop, ((primesLE X).card:ℝ)*Real.log X ≤ 2*X := by
  have four : Real.log 4 < 3/2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    push_cast
    linarith only [Real.log_two_lt_d9]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1/2)),
    eventually_ge_atTop 2] with X h big
  rw [Nat.floor_natCast] at h
  have lg : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [le_div_iff₀ lg] at h
  rw [Nat.primesLE_card_eq_primeCounting]
  linarith only [h, mul_le_mul_of_nonneg_right four.le (Nat.cast_nonneg (α:=ℝ) X)]

theorem theta_le_mul : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℕ, theta (fun _ => 1) X ≤ C*X := by
  obtain ⟨L, h⟩ := eventually_atTop.mp card_primes_mul_log_le
  let c := ∑ p ∈ primesLE L, Real.log p
  have pos : 0 ≤ c := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  refine ⟨c+2, by linarith, ?_⟩
  intro X
  simp only [theta, one_mul]
  rcases le_or_gt L X with hi|lo
  · have total := sum_le_sum (s:=primesLE X) fun p hp =>
      Real.log_le_log (by exact_mod_cast (prime_of_mem_primesLE hp).pos : (0:ℝ) < p)
        (Nat.cast_le (α:=ℝ) |>.mpr (mem_primesLE.mp hp).1)
    rw [sum_const, nsmul_eq_mul] at total
    linarith only [total, h X hi, mul_nonneg pos (Nat.cast_nonneg (α:=ℝ) X)]
  rcases Nat.eq_zero_or_pos X with e|e
  · simp [e]
  have bd := sum_le_sum_of_subset_of_nonneg (primesLE_mono lo.le)
    (f:=fun p : ℕ => Real.log (p:ℝ)) (fun p _ _ => Real.log_natCast_nonneg _)
  exact bd.trans (le_trans (by linarith only [pos] : c ≤ c+2)
    (le_mul_of_one_le_right (by linarith) (by exact_mod_cast e)))

end
end B0141

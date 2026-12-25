module

public import B0073.Statements.Main
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0126.LogRatio

open B0073

namespace Construction

variable (p k : ℕ)

def exponent : ℕ := max 1 (Nat.clog p (k ^ 2 * (Nat.log 2 k + 2)))

def baseOrder : ℕ := p ^ exponent p k

def fieldOrder : ℕ := baseOrder p k ^ 2

def degreeBound : ℕ := (k - 1) * (baseOrder p k - 1)

def earlyCount : ℕ := fieldOrder p k / 2 - degreeBound p k

def lateStart : ℕ := fieldOrder p k - earlyCount p k

def middleCount : ℕ := lateStart p k - earlyCount p k

def pathLength : ℕ := (k + 5) / 2

variable {p k}

theorem eight_le_sq_mul_log (hk : 2 ≤ k) : 8 ≤ k ^ 2 * (Nat.log 2 k + 2) :=
  calc 8 = 2 ^ 2 * 2 := rfl
    _ ≤ k ^ 2 * (Nat.log 2 k + 2) := Nat.mul_le_mul (Nat.pow_le_pow_left hk 2) (by omega)

theorem exponent_pos : 0 < exponent p k :=
  Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)

theorem exponent_eq (hp : 1 < p) (hk : 2 ≤ k) :
    exponent p k = Nat.clog p (k ^ 2 * (Nat.log 2 k + 2)) :=
  max_eq_right (Nat.clog_pos hp (by have := eight_le_sq_mul_log hk; omega))

theorem sq_mul_log_le_baseOrder (hp : 1 < p) : k ^ 2 * (Nat.log 2 k + 2) ≤ baseOrder p k :=
  (Nat.le_pow_clog hp _).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

theorem baseOrder_lt (hp : 1 < p) (hk : 2 ≤ k) :
    baseOrder p k < p * (k ^ 2 * (Nat.log 2 k + 2)) := by
  have h1 := Nat.pow_pred_clog_lt_self p
    (show 1 < k ^ 2 * (Nat.log 2 k + 2) by have := eight_le_sq_mul_log hk; omega)
  have h2 := Nat.clog_pos hp
    (show 1 < k ^ 2 * (Nat.log 2 k + 2) by have := eight_le_sq_mul_log hk; omega)
  unfold baseOrder
  rw [exponent_eq hp hk, ← Nat.succ_pred_eq_of_pos h2, pow_succ, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left h1 (by omega)

theorem four_mul_le_baseOrder (hp : 1 < p) (hk : 2 ≤ k) : 4 * k ≤ baseOrder p k := by
  have h1 := sq_mul_log_le_baseOrder (k := k) hp
  have h2 : 4 * k ≤ k ^ 2 * (Nat.log 2 k + 2) := by
    have e : k ^ 2 = k * k := sq k
    rw [e]
    have : 4 * k ≤ k * k * 2 := by nlinarith
    exact this.trans (Nat.mul_le_mul_left _ (by omega))
  omega

theorem fieldOrder_eq : fieldOrder p k = baseOrder p k * baseOrder p k := sq _

theorem degreeBound_add_one_le (hp : 1 < p) (hk : 2 ≤ k) :
    degreeBound p k + 1 ≤ k * baseOrder p k := by
  have hs := four_mul_le_baseOrder hp hk
  unfold degreeBound
  obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, baseOrder p (a + 1) = b + 1 := ⟨baseOrder p (a + 1) - 1, by omega⟩
  rw [hb, Nat.add_sub_cancel, Nat.add_sub_cancel]
  nlinarith

theorem four_mul_degreeBound_le (hp : 1 < p) (hk : 2 ≤ k) :
    4 * degreeBound p k ≤ fieldOrder p k := by
  have h1 := degreeBound_add_one_le hp hk
  have h2 := four_mul_le_baseOrder hp hk
  rw [fieldOrder_eq]
  nlinarith

theorem earlyCount_add_degreeBound (hp : 1 < p) (hk : 2 ≤ k) :
    earlyCount p k + degreeBound p k = fieldOrder p k / 2 := by
  have := four_mul_degreeBound_le hp hk
  unfold earlyCount
  omega

theorem sixtyfour_le_fieldOrder (hp : 1 < p) (hk : 2 ≤ k) : 64 ≤ fieldOrder p k := by
  have h := four_mul_le_baseOrder hp hk
  rw [fieldOrder_eq]
  nlinarith

theorem eight_mul_earlyCount (hp : 1 < p) (hk : 2 ≤ k) :
    fieldOrder p k + 8 ≤ 8 * earlyCount p k := by
  have h1 := four_mul_degreeBound_le hp hk
  have h2 := earlyCount_add_degreeBound hp hk
  have h3 := sixtyfour_le_fieldOrder hp hk
  omega

theorem one_le_degreeBound (hp : 1 < p) (hk : 2 ≤ k) : 1 ≤ degreeBound p k := by
  have h := four_mul_le_baseOrder hp hk
  unfold degreeBound
  exact Nat.mul_le_mul (by omega : 1 ≤ k - 1) (by omega : 1 ≤ baseOrder p k - 1)

theorem middleCount_le (hp : 1 < p) (hk : 2 ≤ k) :
    middleCount p k ≤ 2 * degreeBound p k + 1 := by
  have h2 := earlyCount_add_degreeBound hp hk
  unfold middleCount lateStart
  omega

theorem earlyCount_lt_lateStart (hp : 1 < p) (hk : 2 ≤ k) :
    earlyCount p k < lateStart p k := by
  have h1 := one_le_degreeBound hp hk
  have h2 := earlyCount_add_degreeBound hp hk
  have h3 : earlyCount p k < fieldOrder p k - earlyCount p k := by omega
  exact h3

theorem earlyCount_le_fieldOrder : earlyCount p k ≤ fieldOrder p k := by
  unfold earlyCount
  omega

theorem lateStart_add_earlyCount : lateStart p k + earlyCount p k = fieldOrder p k := by
  have := earlyCount_le_fieldOrder (p := p) (k := k)
  unfold lateStart
  omega

theorem earlyCount_bounds [Fact p.Prime] (hk : 2 ≤ k) :
    2 * earlyCount p k + 2 * degreeBound p k ≤ fieldOrder p k ∧
      lateStart p k + earlyCount p k = fieldOrder p k ∧ 1 ≤ degreeBound p k ∧
      8 ≤ earlyCount p k := by
  have hp := (Fact.out : p.Prime).one_lt
  have h1 := earlyCount_add_degreeBound hp hk
  have h2 := one_le_degreeBound hp hk
  have h3 := eight_mul_earlyCount hp hk
  have h4 := sixtyfour_le_fieldOrder hp hk
  exact ⟨by omega, lateStart_add_earlyCount, h2, by omega⟩

theorem three_le_pathLength (hk : 2 ≤ k) : 3 ≤ pathLength k := by
  unfold pathLength
  omega

theorem le_two_mul_pathLength : k + 4 ≤ 2 * pathLength k := by
  unfold pathLength
  omega

end Construction

end B0126.LogRatio

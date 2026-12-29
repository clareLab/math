module

public import B0180.Algorithm.SetupFinal
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

variable {d n r T : ℕ}

theorem aff_le {A B x : ℕ} (hT : 1 ≤ T) (hx : x ≤ T) : A + B * x ≤ (A + B) * T := by
  nlinarith [Nat.mul_le_mul_left B hx, Nat.le_mul_of_pos_right A hT]

theorem prod_sq_le {X Y a b : ℕ} (hX : X ≤ a * T) (hY : Y ≤ b * T) : X * Y ≤ a * b * T ^ 2 :=
  (Nat.mul_le_mul hX hY).trans (le_of_eq (by ring))

theorem lin_sq_le {X a : ℕ} (hT : 1 ≤ T) (hX : X ≤ a * T) : X ≤ a * T ^ 2 :=
  hX.trans (Nat.mul_le_mul_left a (by nlinarith))

theorem const_sq_le {c : ℕ} (hT : 1 ≤ T) : c ≤ c * T ^ 2 :=
  Nat.le_mul_of_pos_right c (by positivity)

theorem shiftCount_le (hd : 2 ≤ d) (hr : 1 ≤ r) :
    (2 * (3 * c1B d * r) + 1) ^ d ≤ bigM d * r ^ d := by
  have h1 : (2 * (3 * c1B d * r) + 1) ^ d ≤ (7 * c0B d + 7 * c1B d) ^ d * r ^ d := by
    rw [← mul_pow]
    refine Nat.pow_le_pow_left ?_ d
    have := one_le_c0B d
    nlinarith
  exact h1.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (seven_le d) d).trans
    (constBound_pow hd)))

def positiveA (d : ℕ) := 3000 + d * 900 + comparisonCost d + d * 100 + boxRowsCost d

def positiveB (d : ℕ) := d * c0B d * 1000

theorem positiveCost_eq (d r : ℕ) : positiveCost d r = positiveA d + positiveB d * r := by
  unfold positiveCost positiveA positiveB
  ring

def positiveCoef (d : ℕ) := 550 + d * 400 + bigM d * (150 + d * 400 + positiveA d + positiveB d)

theorem positiveStage_le (hT : 1 ≤ T) (hr : r ≤ T) (hN : positiveCount d r ≤ bigM d * T) :
    positiveStageCost d r ≤ positiveCoef d * T ^ 2 := by
  have h1 : 150 + d * 400 + positiveCost d r ≤ (150 + d * 400 + positiveA d + positiveB d) * T := by
    rw [positiveCost_eq, ← add_assoc]
    exact aff_le hT hr
  have h2 := prod_sq_le hN h1
  have h3 := const_sq_le (c := 550 + d * 400) hT
  unfold positiveStageCost positiveCoef
  nlinarith

def shiftA (d : ℕ) := 1200 + d * 2600

def shiftB (d : ℕ) := d * c1B d * 1500

theorem displacement_eq (d r : ℕ) : displacementCost d (3 * c1B d * r) =
    200 + (2 * (3 * c1B d * r) + 1) ^ d * (shiftA d + shiftB d * r) + d * 400 := by
  unfold displacementCost selectCost shiftA shiftB
  ring

def prepCoef (d : ℕ) :=
  1000 + d * 300 + countCost d + (200 + d * 400 + bigM d * (shiftA d + shiftB d))

theorem prepCost_le (hT : 1 ≤ T) (hr : r ≤ T)
    (hN : (2 * (3 * c1B d * r) + 1) ^ d ≤ bigM d * T) : prepCost d r ≤ prepCoef d * T ^ 2 := by
  have h1 := prod_sq_le hN (aff_le (A := shiftA d) (B := shiftB d) hT hr)
  have h2 := const_sq_le (c := 1000 + d * 300 + countCost d + 200 + d * 400) hT
  unfold prepCost prepCoef
  rw [displacement_eq]
  nlinarith

def nbA' (d : ℕ) := 3000 + d * 900 + d * 200 + boxRowsCost d

def nbB (d : ℕ) := d * (3 * c0B d + 3 * c1B d) * 500

theorem neighborCost_eq (d r : ℕ) : neighborCost d r = nbA' d + nbB d * r := by
  unfold neighborCost nbA' nbB
  ring

def upperA (d : ℕ) := 200 + d * (347 + levelCostBound d)

def upperB (d : ℕ) := d * (47 + (rowCost d + expandCost d (kNorm d)))

theorem upperCost_eq (d N : ℕ) : upperCost d (kNorm d) d N = upperA d + upperB d * N := by
  unfold upperCost upperStepCost passCost upperA upperB
  ring

def stepCoef (d : ℕ) := prepCoef d + 1000 + d * 200 +
  (50 + bigM d * (150 + d * 400 + nbA' d + nbB d)) + (upperA d + upperB d * bigM d ^ 3) +
  (100 + bigM d ^ 3 * (1100 + d * 400))

theorem neighborStepCost_le (hT : 1 ≤ T) (hr : r ≤ T)
    (hN : (2 * (3 * c1B d * r) + 1) ^ d ≤ bigM d * T) (hB : boxCount d r ≤ bigM d * T)
    {N : ℕ} (hU : N ≤ bigM d ^ 3 * T) : neighborStepCost d r N N ≤ stepCoef d * T ^ 2 := by
  have h1 := prepCost_le hT hr hN
  have h2 : 150 + d * 400 + neighborCost d r ≤ (150 + d * 400 + nbA' d + nbB d) * T := by
    rw [neighborCost_eq, ← add_assoc]
    exact aff_le hT hr
  have h3 := prod_sq_le hB h2
  have h4 : upperCost d (kNorm d) d N ≤ (upperA d + upperB d * bigM d ^ 3) * T ^ 2 := by
    rw [upperCost_eq]
    refine lin_sq_le hT ?_
    have a := Nat.mul_le_mul_left (upperB d) hU
    have b := Nat.le_mul_of_pos_right (upperA d) hT
    nlinarith
  have h5 : copyCost d N ≤ (100 + bigM d ^ 3 * (1100 + d * 400)) * T ^ 2 := by
    unfold copyCost
    refine lin_sq_le hT ?_
    have a := Nat.mul_le_mul_right (1100 + d * 400) hU
    have b := Nat.le_mul_of_pos_right 100 hT
    nlinarith
  have h6 := const_sq_le (c := 1000 + d * 200 + 50) hT
  unfold neighborStepCost stepCoef
  nlinarith

def descentA (d : ℕ) := 1139 + d * (1147 + levelCostBound d + d * 200 + baseCost d) + d * 400

def descentB (d : ℕ) := d * (47 + (rowCost d + expandCost d (kD d))) + (47 + rowCost d)

theorem descentCost_eq (d N : ℕ) : descentCost d d N = descentA d + descentB d * N := by
  unfold descentCost stepCost passCost lastCost descentA descentB
  ring

def budget (d : ℕ) := headCost d + positiveCoef d + 1050 + (50 + nNb d * (47 + stepCoef d)) +
  100 + (descentA d + descentB d * (3 * bigM d ^ 5))

theorem setupCost_le (hT : 1 ≤ T) (hn : n + 1 = T) (hr : r ≤ T)
    (hP : positiveCount d r ≤ bigM d * T)
    (hN : (2 * (3 * c1B d * r) + 1) ^ d ≤ bigM d * T) (hB : boxCount d r ≤ bigM d * T)
    {N L : ℕ} (hU : N ≤ bigM d ^ 3 * T) (hL : L ≤ 3 * bigM d ^ 5 * T) :
    setupCost d n r N N L ≤ budget d * T ^ 2 := by
  have h1 := const_sq_le (c := headCost d) hT
  have h2 := positiveStage_le hT hr hP
  have h3 : listCost n ≤ 1050 * T ^ 2 := by
    unfold listCost
    subst hn
    nlinarith
  have h4 := neighborStepCost_le hT hr hN hB hU
  have h5 : 50 + nNb d * (47 + neighborStepCost d r N N) ≤
      (50 + nNb d * (47 + stepCoef d)) * T ^ 2 := by
    have := const_sq_le (c := 50 + nNb d * 47) hT
    have := Nat.mul_le_mul_left (nNb d) h4
    nlinarith
  have h6 := const_sq_le (c := 100) hT
  have h7 : descentCost d d L ≤ (descentA d + descentB d * (3 * bigM d ^ 5)) * T ^ 2 := by
    rw [descentCost_eq]
    refine lin_sq_le hT ?_
    have a := Nat.mul_le_mul_left (descentB d) hL
    have b := Nat.le_mul_of_pos_right (descentA d) hT
    nlinarith
  unfold setupCost budget
  nlinarith

end B0180.Ram

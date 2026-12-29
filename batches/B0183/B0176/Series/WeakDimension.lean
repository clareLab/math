module

public import B0176.Series.Equivalences
public import B0176.Statements.Auxiliary
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u w

namespace Series

variable {B : Type u} {X : Type w}

open scoped Classical in
def letter [Ring B] (x : X) : Series B X := ⟨fun w => if w = [x] then 1 else 0⟩

theorem coeff_letter_mul_nil [Ring B] (x : X) (f : Series B X) :
    (letter x * f).coeff [] = 0 := by
  rw [coeff_mul]
  simp [letter]

theorem coeff_mul_letter_singleton [Ring B] (x : X) (f : Series B X) :
    (f * letter x).coeff [x] = f.coeff [] := by
  rw [coeff_mul]
  simp [letter, Finset.sum_range_succ]

theorem C_mul_comm [CommRing B] (b : B) (f : Series B X) : C b * f = f * C b := by
  ext w
  rw [coeff_C_mul, coeff_mul_C, mul_comm]

theorem not_weakDimensionLEOne [CommRing B] [IsDomain B] (x : X) {a : B} (ha : a ≠ 0)
    (hu : ¬ IsUnit a) : ¬ WeakDimensionLEOne (Series B X) := by
  intro h
  let A : Mat (Series B X) 1 2 := !![C a, letter x]
  let R : Mat (Series B X) 2 1 := !![letter x; -C a]
  have hAR : A * (1 : Mat (Series B X) 2 2) * R = 0 := by
    rw [Matrix.mul_one]
    refine Matrix.ext fun i k => ?_
    rw [Subsingleton.elim i 0, Subsingleton.elim k 0, Matrix.mul_apply, Fin.sum_univ_two]
    show C a * letter x + letter x * -C a = 0
    rw [mul_neg, C_mul_comm, add_neg_cancel]
  obtain ⟨l, U, D, hAUD, hDR⟩ := h A 2 1 1 R hAR
  have hD : ∀ k, (D k 0).coeff [] = (D k 1).coeff [x] * a := by
    intro k
    have h1 : (D * R) k 0 = 0 := by rw [hDR, Matrix.zero_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
    have h1' : D k 0 * letter x + D k 1 * -C a = 0 := h1
    rw [mul_neg, add_neg_eq_zero] at h1'
    have h3 : (D k 0 * letter x).coeff [x] = (D k 1 * C a).coeff [x] := by rw [h1']
    rw [coeff_mul_letter_singleton, coeff_mul_C] at h3
    exact h3
  have hy : ∀ k, ((A * U) 0 k).coeff [] = a * (U 0 k).coeff [] := by
    intro k
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    show (C a * U 0 k + letter x * U 1 k).coeff [] = a * (U 0 k).coeff []
    rw [coeff_add, coeff_C_mul, coeff_letter_mul_nil, add_zero]
  have h00 : C a = ∑ k, (A * U) 0 k * D k 0 := by
    have := congrFun (congrFun hAUD 0) 0
    rw [Matrix.mul_one, Matrix.mul_apply] at this
    exact this
  have hc := congrArg constantCoeff h00
  rw [constantCoeff_C, map_sum] at hc
  simp only [map_mul, constantCoeff_apply, hy, hD] at hc
  have hsum : ∑ k, a * (U 0 k).coeff [] * ((D k 1).coeff [x] * a) =
      a * (a * ∑ k, (U 0 k).coeff [] * (D k 1).coeff [x]) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at hc
  have h1 : a * ∑ k, (U 0 k).coeff [] * (D k 1).coeff [x] = 1 := by
    have h2 : a * 1 = a * (a * ∑ k, (U 0 k).coeff [] * (D k 1).coeff [x]) := by
      rw [mul_one]
      exact hc
    exact (mul_left_cancel₀ ha h2).symm
  exact hu ⟨⟨a, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

end Series

end B0176

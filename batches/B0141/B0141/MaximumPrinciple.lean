module

public import B0141.SieveTable
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0141
open Finset

noncomputable section

def realBounded (e : ℕ → ℝ) (p q : ℕ) : ℝ := if p ≤ 16*q then e (gridFloor p q) else 3/10^5

def realInterior (e : ℕ → ℝ) (p q : ℕ) : ℝ :=
  if p ≤ 16*q then (if gridFloor p q = 0 then 0 else e (gridFloor p q)) else 0

def realRecursion (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  (4*realBounded e (gridScaled j) 2 + ∑ i ∈ range 98, (2*i+5:ℝ) *
    (if gridScaled j ≤ i+3 then 1 else realBounded e (gridScaled j - (i+3)) (i+3))) / 10^4

def realInteriorSum (e : ℕ → ℝ) (j : ℕ) : ℝ :=
  (4*realInterior e (gridScaled j) 2 + ∑ i ∈ range 98, (2*i+5:ℝ) *
    (if gridScaled j ≤ i+3 then 0 else realInterior e (gridScaled j - (i+3)) (i+3))) / 10^4

def deficit (j : ℕ) : ℝ := deficitBound j / 10^18

def comparisonWeight (j : ℕ) : ℝ := scaledComparisonVector j / 10^12

theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    (((List.range n).map f).sum : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, ih, sum_range_succ]
    simp

theorem gridFloor_le {p q : ℕ} (h : p ≤ 16*q) : gridFloor p q ≤ 720 := by
  unfold gridFloor
  split
  · exact (show 100*p/q ≤ 500 from Nat.div_le_of_le_mul (by omega)).trans (by norm_num)
  · have : (20*p - 100*q)/q ≤ 220 := Nat.div_le_of_le_mul (by omega)
    omega

theorem bounded_cast (p q : ℕ) :
    (boundedValue deficitBound p q : ℝ) = 10^18 * realBounded deficit p q := by
  unfold boundedValue realBounded deficit
  split
  · field_simp
  · norm_num

theorem interior_cast (p q : ℕ) :
    (interiorValue scaledComparisonVector p q : ℝ) = 10^12 * realInterior comparisonWeight p q := by
  unfold interiorValue realInterior comparisonWeight
  split_ifs
  · simp
  · field_simp
  · simp

theorem recursion_cast (j : ℕ) :
    (recursionSum deficitBound j : ℝ) = 10^22 * realRecursion deficit j := by
  unfold recursionSum realRecursion
  rw [Nat.cast_add, list_sum_range, Nat.cast_mul, bounded_cast]
  have e : ∀ i ∈ range 98, (((2*i+5) * (if gridScaled j ≤ i+3 then 10^18 else
      boundedValue deficitBound (gridScaled j - (i+3)) (i+3)) : ℕ) : ℝ) =
      10^18 * ((2*i+5:ℝ) * (if gridScaled j ≤ i+3 then 1 else
        realBounded deficit (gridScaled j - (i+3)) (i+3))) := by
    intro i _
    split_ifs
    · push_cast
      ring
    · rw [Nat.cast_mul, bounded_cast]
      push_cast
      ring
  rw [sum_congr rfl e, ← mul_sum]
  push_cast
  ring

theorem interiorSum_cast (j : ℕ) :
    (interiorSum scaledComparisonVector j : ℝ) = 10^16 * realInteriorSum comparisonWeight j := by
  unfold interiorSum realInteriorSum
  rw [Nat.cast_add, list_sum_range, Nat.cast_mul, interior_cast]
  have e : ∀ i ∈ range 98, (((2*i+5) * (if gridScaled j ≤ i+3 then 0 else
      interiorValue scaledComparisonVector (gridScaled j - (i+3)) (i+3)) : ℕ) : ℝ) =
      10^12 * ((2*i+5:ℝ) * (if gridScaled j ≤ i+3 then 0 else
        realInterior comparisonWeight (gridScaled j - (i+3)) (i+3))) := by
    intro i _
    split_ifs
    · simp
    · rw [Nat.cast_mul, interior_cast]
      push_cast
      ring
  rw [sum_congr rfl e, ← mul_sum]
  push_cast
  ring

theorem deficit_recursion {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 720) :
    realRecursion deficit j ≤ deficit j := by
  have t := deficitBound_recursion (j-1) (by omega)
  rw [Nat.sub_add_cancel h1] at t
  have c : (recursionSum deficitBound j : ℝ) ≤ 10^4*deficitBound j := by exact_mod_cast t
  rw [recursion_cast] at c
  show realRecursion deficit j ≤ (deficitBound j : ℝ) / 10^18
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem comparisonWeight_recursion {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 720) :
    realInteriorSum comparisonWeight j ≤ 683/1000*comparisonWeight j := by
  have t := scaledComparisonVector_recursion (j-1) (by omega)
  rw [Nat.sub_add_cancel h1] at t
  have c : (1000*interiorSum scaledComparisonVector j : ℝ) ≤ 683*10^4*scaledComparisonVector j := by
    exact_mod_cast t
  rw [interiorSum_cast] at c
  show realInteriorSum comparisonWeight j ≤ 683/1000*((scaledComparisonVector j : ℝ) / 10^12)
  linarith

theorem deficit_zero : deficit 0 = 1 := by
  unfold deficit
  rw [deficitBound_bounds.1]
  norm_num

theorem comparisonWeight_pos {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 720) : 0 < comparisonWeight j := by
  have t := scaledComparisonVector_ge (j-1) (by omega)
  rw [Nat.sub_add_cancel h1] at t
  unfold comparisonWeight
  have : (10^8:ℝ) ≤ scaledComparisonVector j := by exact_mod_cast t
  exact div_pos (by linarith) (by norm_num)

theorem bounded_sub_le {E : ℕ → ℝ} {μ : ℝ} (h0 : E 0 ≤ 1)
    (hμ : ∀ k, 1 ≤ k → k ≤ 720 → E k - deficit k ≤ μ * comparisonWeight k) (p q : ℕ) :
    realBounded E p q - realBounded deficit p q ≤ μ * realInterior comparisonWeight p q := by
  unfold realBounded realInterior
  split_ifs with h z
  · rw [z, deficit_zero]
    linarith
  · exact hμ _ (by omega) (gridFloor_le h)
  · simp

theorem recursion_sub_le {E : ℕ → ℝ} {μ : ℝ} (h0 : E 0 ≤ 1)
    (hμ : ∀ k, 1 ≤ k → k ≤ 720 → E k - deficit k ≤ μ * comparisonWeight k) (j : ℕ) :
    realRecursion E j - realRecursion deficit j ≤ μ * realInteriorSum comparisonWeight j := by
  unfold realRecursion realInteriorSum
  have first := bounded_sub_le h0 hμ (gridScaled j) 2
  have rest : ∀ i ∈ range 98,
      (2*i+5:ℝ) * (if gridScaled j ≤ i+3 then 1 else realBounded E (gridScaled j - (i+3)) (i+3)) -
        (2*i+5:ℝ) * (if gridScaled j ≤ i+3 then 1 else
          realBounded deficit (gridScaled j - (i+3)) (i+3)) ≤
      μ * ((2*i+5:ℝ) * (if gridScaled j ≤ i+3 then 0 else
        realInterior comparisonWeight (gridScaled j - (i+3)) (i+3))) := by
    intro i _
    have c : (0:ℝ) ≤ 2*i+5 := by positivity
    split_ifs
    · simp
    · have b := bounded_sub_le h0 hμ (gridScaled j - (i+3)) (i+3)
      nlinarith [mul_le_mul_of_nonneg_left b c]
  have s := sum_le_sum rest
  rw [sum_sub_distrib, ← mul_sum] at s
  linarith

theorem maximum_principle (E : ℕ → ℝ) (h0 : E 0 ≤ 1)
    (hrec : ∀ j, 1 ≤ j → j ≤ 720 → E j ≤ realRecursion E j) :
    ∀ j ≤ 720, E j ≤ deficit j := by
  have ne : (Icc 1 720).Nonempty := ⟨1, by simp⟩
  set μ := max ((Icc 1 720).sup' ne fun j => (E j - deficit j) / comparisonWeight j) 0 with hμdef
  have μ0 : 0 ≤ μ := le_max_right _ _
  have hμ : ∀ k, 1 ≤ k → k ≤ 720 → E k - deficit k ≤ μ * comparisonWeight k := by
    intro k h1 h2
    have pk := comparisonWeight_pos h1 h2
    have : (E k - deficit k) / comparisonWeight k ≤ μ :=
      (le_sup' (fun j => (E j - deficit j) / comparisonWeight j) (mem_Icc.mpr ⟨h1, h2⟩)).trans
        (le_max_left _ _)
    rwa [div_le_iff₀ pk] at this
  have step : ∀ k, 1 ≤ k → k ≤ 720 → E k - deficit k ≤ 683/1000*μ * comparisonWeight k := by
    intro k h1 h2
    have a := hrec k h1 h2
    have b := deficit_recursion h1 h2
    have c := recursion_sub_le h0 hμ k
    have d := mul_le_mul_of_nonneg_left (comparisonWeight_recursion h1 h2) μ0
    linarith
  have bound : (Icc 1 720).sup' ne (fun j => (E j - deficit j) / comparisonWeight j)
      ≤ 683/1000*μ := by
    refine sup'_le ne _ fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_Icc.mp hk
    rw [div_le_iff₀ (comparisonWeight_pos h1 h2)]
    exact step k h1 h2
  have μle : μ ≤ 683/1000*μ := max_le bound (by linarith)
  have μz : μ = 0 := by linarith
  intro j hj
  rcases Nat.eq_zero_or_pos j with z|z
  · rw [z, deficit_zero]
    exact h0
  · have := hμ j z hj
    rw [μz, zero_mul] at this
    linarith

end
end B0141

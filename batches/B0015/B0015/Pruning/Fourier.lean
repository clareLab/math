module

public import B0015.Gadgets.Parity
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0015.Search

open Finset

variable {d : ℕ}

def walsh (i a : Vec d) : ℚ := if parity i a then -1 else 1

def fullGrid (sign : Vec d → Vec d → ℚ) (a b : Vec d) : ℚ :=
  ∑ i : Vec d, ∑ j : Vec d, sign i j * (if parity i a then -1 else 1) *
    (if parity j b then -1 else 1)

private def base (d : ℕ) : Vec d := fun _ => false
private def modes (d : ℕ) := (univ : Finset (Vec d)).erase (base d)

private theorem transpose (x y : Vec d) : parity x y = parity y x := by
  have aux (n : ℕ) : partialXor x y n = partialXor y x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [partialXor, partialXor, ih]
      by_cases h : n < d <;> simp [h, Bool.and_comm]
  exact aux d

private theorem base_walsh (a : Vec d) : walsh (base d) a = 1 := by
  have zero (n : ℕ) : partialXor (base d) a n = false := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [partialXor, ih]
      by_cases h : n < d <;> simp [h, base]
  simp [walsh, parity, zero]

private theorem shifted (x a : Vec d) (i : Fin d) :
    walsh x (change i a) = (if x i then -1 else 1) * walsh x a := by
  unfold walsh
  rw [transpose x, parity_change, transpose a]
  cases x i <;> cases parity x a <;> simp

theorem orth {x y : Vec d} (ne : x ≠ y) : ∑ a, walsh x a * walsh y a = 0 := by
  obtain ⟨i, diff⟩ := Function.ne_iff.mp ne
  have flip (a : Vec d) :
      walsh x (change i a) * walsh y (change i a) = -(walsh x a * walsh y a) := by
    rw [shifted, shifted]
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at diff ⊢
  have perm := Equiv.sum_comp (changeEquiv i) (fun a => walsh x a * walsh y a)
  change (∑ a, walsh x (change i a) * walsh y (change i a)) = _ at perm
  simp_rw [flip, sum_neg_distrib] at perm
  linarith

private theorem center {i : Vec d} (hi : i ∈ modes d) : ∑ a, walsh i a = 0 := by
  simpa only [base_walsh, mul_one] using orth (mem_erase.mp hi).1

private def expand (s : Vec d → ℚ) (a : Vec d) : ℚ :=
  ∑ i ∈ modes d, s i * walsh i a

private theorem centered (s : Vec d → ℚ) : ∑ a, expand s a = 0 := by
  unfold expand
  rw [sum_comm]
  exact sum_eq_zero fun i hi => by rw [← mul_sum, center hi, mul_zero]

private theorem parseval (s : Vec d → ℚ) :
    ∑ a, (expand s a)^2 = (∑ i ∈ modes d, (s i)^2) * (2 : ℚ)^d := by
  have read (i : Vec d) (hi : i ∈ modes d) :
      ∑ a, expand s a * walsh i a = s i * (2 : ℚ)^d := by
    simp only [expand, sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum]
    rw [sum_eq_single_of_mem i hi]
    · have unit (a : Vec d) : walsh i a * walsh i a = 1 := by unfold walsh; split <;> simp
      simp [unit, Vec]
    · intro j _ ne
      rw [orth ne, mul_zero]
  calc
    _ = ∑ a, ∑ i ∈ modes d, s i * (expand s a * walsh i a) := by
      apply sum_congr rfl
      intro a _
      rw [pow_two]
      conv_lhs => rhs; unfold expand
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [sum_comm, sum_mul]
      exact sum_congr rfl fun i hi => by rw [← mul_sum, read i hi]; ring

private def mixed (s : Vec d → Vec d → ℚ) (a b : Vec d) : ℚ :=
  expand (fun i => expand (s i) b) a

private theorem mixed_mass (s : Vec d → Vec d → ℚ) (unit : ∀ i j, |s i j| = 1) :
    ∑ a, ∑ b, (mixed s a b)^2 = ∑ _a : Vec d, ∑ _b : Vec d, ((2 : ℚ)^d - 1)^2 := by
  have square (i j : Vec d) : (s i j)^2 = 1 := by rw [← sq_abs, unit, one_pow]
  have count : ((modes d).card : ℚ) = (2 : ℚ)^d - 1 := by
    rw [modes, card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos]
    simp [Vec]
  unfold mixed
  rw [sum_comm]
  simp_rw [parseval]
  rw [← sum_mul, sum_comm]
  simp_rw [parseval, square]
  simp only [sum_const, nsmul_eq_mul, count, card_univ, mul_one]
  simp [Vec]
  ring

private theorem split_grid (s : Vec d → Vec d → ℚ) (a b : Vec d) :
    fullGrid s a b = mixed s a b + expand (fun i => s i (base d)) a +
      ∑ j, s (base d) j * walsh j b := by
  have row (i : Vec d) : (∑ j, s i j * walsh i a * walsh j b) =
      expand (s i) b * walsh i a + s i (base d) * walsh i a := by
    rw [← sum_erase_add _ _ (mem_univ (base d)), base_walsh, mul_one]
    unfold expand modes
    rw [sum_mul]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  change (∑ i, ∑ j, s i j * walsh i a * walsh j b) = _
  rw [← sum_erase_add _ _ (mem_univ (base d)), base_walsh]
  simp only [mul_one]
  rw [sum_congr (s₂ := univ.erase (base d)) rfl (fun i _ => row i), sum_add_distrib]
  rfl

private theorem mixed_peak (r c : Vec d → ℚ) (s : Vec d → Vec d → ℚ)
    (unit : ∀ i j, |s i j| = 1) :
    ∃ a b, (2 : ℚ)^d - 1 ≤ |r a + c b + mixed s a b| := by
  have rows (a) : ∑ b, mixed s a b = 0 := by
    change (∑ b, ∑ i ∈ modes d, expand (s i) b * walsh i a) = 0
    rw [sum_comm]
    exact sum_eq_zero fun i _ => by rw [← sum_mul, centered, zero_mul]
  have cols (b) : ∑ a, mixed s a b = 0 := centered _
  have cross : ∑ a, ∑ b, (r a + c b) * mixed s a b = 0 := by
    simp_rw [add_mul, sum_add_distrib]
    apply add_eq_zero_iff_eq_neg.mpr
    rw [sum_comm (f := fun a b => c b * mixed s a b)]
    simp_rw [← mul_sum, rows, cols, mul_zero, sum_const_zero, neg_zero]
  have lower : (∑ a, ∑ b, (mixed s a b)^2) ≤ ∑ a, ∑ b, (r a + c b + mixed s a b)^2 := by
    calc
      _ = (∑ a, ∑ b, (mixed s a b)^2) + 2 * ∑ a, ∑ b, (r a + c b) * mixed s a b := by
        rw [cross, mul_zero, add_zero]
      _ ≤ _ := by
        simp only [Finset.mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        nlinarith only [sq_nonneg (r a + c b)]
  rw [mixed_mass s unit] at lower
  by_contra miss
  apply lower.not_gt
  refine sum_lt_sum_of_nonempty univ_nonempty fun a _ =>
    sum_lt_sum_of_nonempty univ_nonempty fun b _ => ?_
  exact sq_lt_sq.mpr ((lt_of_not_ge (fun h => miss ⟨a, b, h⟩)).trans_le (le_abs_self _))

theorem walsh_peak (r c : Vec d → ℚ) (e sign : Vec d → Vec d → ℚ)
    (err : ∀ a b, |e a b| ≤ 2) (unit : ∀ i j, |sign i j| = 1) :
    ∃ a b, (2 : ℚ)^d - 3 ≤ |r a + c b + e a b + fullGrid sign a b| := by
  let r' := fun a => r a + expand (fun i => sign i (base d)) a
  let c' := fun b => c b + ∑ j, sign (base d) j * walsh j b
  obtain ⟨a, b, peak⟩ := mixed_peak r' c' sign unit
  refine ⟨a, b, ?_⟩
  have split : r' a + c' b + mixed sign a b = r a + c b + e a b + fullGrid sign a b - e a b := by
    rw [split_grid]
    unfold r' c'
    ring
  rw [split] at peak
  linarith only [peak.trans (abs_sub _ _), err a b]

end B0015.Search

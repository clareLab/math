module

public import B0035.Floor

@[expose] public section

open Finset

namespace B0035
open Statements

noncomputable section

def arc (n : ℕ) (i u : ZMod n) : ℤ := lift n (u - i)

def hd (n : ℕ) (i u : ZMod n) : ℤ := (i.val : ℤ) + arc n i u

def winding (n : ℕ) (i u : ZMod n) : ℤ := (hd n i u - u.val) / n

def windingSum (n : ℕ) [NeZero n] (Q : Matrix (ZMod n) (ZMod n) ℝ) : ℝ :=
  ∑ i, ∑ u, Q i u * winding n i u

def cr (n : ℕ) (y : ℤ) (j v : ZMod n) : ℤ := ncnt n y j.val (hd n j v)

def npair (n : ℕ) (c : ℤ) (i u j v : ZMod n) : ℤ :=
  ncnt n c ((i.val : ℤ) + j.val + 1) (hd n i u + hd n j v)

end

variable {n : ℕ} [NeZero n]

theorem hd_cast (i u : ZMod n) : ((hd n i u : ℤ) : ZMod n) = u := by
  unfold hd arc
  rw [Int.cast_add, cast_val, lift_cast]
  ring

theorem hd_dvd (i u : ZMod n) : (n : ℤ) ∣ hd n i u - u.val := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hd_cast, cast_val, sub_self]

theorem hd_eq (i u : ZMod n) : hd n i u = u.val + n * winding n i u := by
  unfold winding
  rw [Int.mul_ediv_cancel' (hd_dvd i u)]
  ring

theorem cr_eq (y : ℤ) (j v : ZMod n) :
    cr n y j v = winding n j v + ((v.val : ℤ) - y) / n - ((j.val : ℤ) - y) / n := by
  unfold cr ncnt
  rw [hd_eq, show (v.val : ℤ) + n * winding n j v - y = (v.val - y) + n * winding n j v by ring,
    Int.add_mul_ediv_left _ _ (npos (n := n)).ne']
  ring

variable {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem sum_mul_col (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (g : ZMod n → ℝ) :
    ∑ j, ∑ v, Q j v * g v = ∑ v, g v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hQ, one_mul]

theorem sum_mul_row (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (g : ZMod n → ℝ) :
    ∑ j, ∑ v, Q j v * g j = ∑ j, g j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hQ, one_mul]

theorem sum_mul_cr_eq_windingSum (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (y : ℤ) :
    ∑ j, ∑ v, Q j v * (cr n y j v : ℝ) = windingSum n Q := by
  have e : ∀ j v, Q j v * (cr n y j v : ℝ) = Q j v * (winding n j v : ℝ)
      + Q j v * ((((v.val : ℤ) - y) / n : ℤ) : ℝ) - Q j v * ((((j.val : ℤ) - y) / n : ℤ) : ℝ) := by
    intro j v
    rw [cr_eq]
    push_cast
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [sum_mul_col hQ (fun v => ((((v.val : ℤ) - y) / n : ℤ) : ℝ)),
    sum_mul_row hQ (fun j => ((((j.val : ℤ) - y) / n : ℤ) : ℝ))]
  unfold windingSum
  ring

theorem head_shift (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (y ρ : ℤ) :
    ∑ j, ∑ v, Q j v * (ncnt n y (hd n j v) (hd n j v + ρ) : ℝ) = ρ := by
  have hn : (n : ℤ) ≠ 0 := (npos (n := n)).ne'
  have e : ∀ j v, ncnt n y (hd n j v) (hd n j v + ρ) =
      ((v.val : ℤ) + (ρ - y)) / n - ((v.val : ℤ) + -y) / n := by
    intro j v
    unfold ncnt
    rw [hd_eq,
      show (v.val : ℤ) + n * winding n j v + ρ - y = (v.val + (ρ - y)) + n * winding n j v by ring,
      show (v.val : ℤ) + n * winding n j v - y = (v.val + -y) + n * winding n j v by ring,
      Int.add_mul_ediv_left _ _ hn, Int.add_mul_ediv_left _ _ hn]
    ring
  simp only [e]
  rw [sum_mul_col hQ (fun v => (((((v.val : ℤ) + (ρ - y)) / n - ((v.val : ℤ) + -y) / n : ℤ)) : ℝ)),
    ← Int.cast_sum, Finset.sum_sub_distrib, hermite_identity, hermite_identity]
  push_cast
  ring

omit [NeZero n] in
theorem npair_split_row (c : ℤ) (i u j v : ZMod n) :
    npair n c i u j v = cr n (c - i.val - 1) j v
      + ncnt n (c - i.val - 1) (hd n j v) (hd n j v + (arc n i u - 1)) := by
  unfold npair cr ncnt
  rw [show hd n i u + hd n j v - c = hd n j v + (arc n i u - 1) - (c - i.val - 1) by
      unfold hd; ring,
    show (i.val : ℤ) + j.val + 1 - c = j.val - (c - i.val - 1) by ring]
  ring

omit [NeZero n] in
theorem npair_split_col (c : ℤ) (i u j v : ZMod n) :
    npair n c i u j v = ncnt n (c - hd n i u) ((j.val : ℤ) - (arc n i u - 1)) j.val
      + cr n (c - hd n i u) j v := by
  unfold npair cr ncnt
  rw [show hd n i u + hd n j v - c = hd n j v - (c - hd n i u) by ring,
    show (i.val : ℤ) + j.val + 1 - c = (j.val - (arc n i u - 1)) - (c - hd n i u) by
      unfold hd; ring]
  ring

theorem row_identity (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (c : ℤ) (i u : ZMod n) :
    ∑ j, ∑ v, Q j v * (npair n c i u j v : ℝ) = windingSum n Q + arc n i u - 1 := by
  simp only [npair_split_row c i u, Int.cast_add, mul_add, Finset.sum_add_distrib]
  rw [sum_mul_cr_eq_windingSum hQ, head_shift hQ]
  push_cast
  ring

theorem abar_eq (a : ℕ) (i j : ZMod n) : abar n a i j = fZ n a ((i.val : ℤ) + j.val + 1) := by
  unfold abar
  rw [← fZ_cast]
  congr 1
  simp only [Int.cast_add, Int.cast_one, cast_val]

theorem bbar_eq_hd (a : ℕ) (i u j v : ZMod n) :
    bbar n a u v = fZ n a (hd n i u + hd n j v) := by
  unfold bbar
  rw [← fZ_cast]
  congr 1
  rw [Int.cast_add, hd_cast, hd_cast]

theorem abs_abar_sub_bbar_eq_npair (a : ℕ) (i u j v : ZMod n) :
    |abar n a i j - bbar n a u v| = |npair n 0 i u j v - npair n a i u j v| := by
  unfold npair
  rw [abar_eq, bbar_eq_hd a i u j v, abs_sub_comm (fZ n a _), fZ_sub]

end B0035

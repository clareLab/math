module

public import B0035.Basic

@[expose] public section

open Finset

namespace B0035
open Statements

variable {n a : ℕ} [NeZero n]

omit [NeZero n] in
theorem aadj_symm (i j : ZMod n) : aadj n a i j = aadj n a j i := by
  unfold aadj abar
  by_cases h : i = j
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm i j]

omit [NeZero n] in
theorem badj_symm (u v : ZMod n) : badj n a u v = badj n a v u := by
  unfold badj bbar
  by_cases h : u = v
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), add_comm u v]

section

theorem sum_aadj (P : Params n a) : ∑ i, ∑ j, aadj n a i j = n * a - (a - 1) := by
  have row : ∀ i : ZMod n, ∑ j, aadj n a i j = a - fV n a (2 * i + 1) := by
    intro i
    unfold aadj abar
    rw [sum_ite_eq_zero]
    have : ∑ j, fV n a (i + j + 1) = ∑ j, fV n a (i + 1 + j) :=
      Finset.sum_congr rfl fun j _ => by rw [add_right_comm]
    rw [this, sum_shift (i + 1) (fV n a), sum_fV P, ← two_mul]
  rw [Finset.sum_congr rfl fun i _ => row i, Finset.sum_sub_distrib, sum_fV_two_mul_add_one P,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

theorem sum_badj (P : Params n a) : ∑ u, ∑ v, badj n a u v = n * a - (a + 1) := by
  have row : ∀ u : ZMod n, ∑ v, badj n a u v = a - fV n a (2 * u) := by
    intro u
    unfold badj bbar
    rw [sum_ite_eq_zero, sum_shift u (fV n a), sum_fV P, ← two_mul]
  rw [Finset.sum_congr rfl fun u _ => row u, Finset.sum_sub_distrib, sum_fV_two_mul P,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]

variable {Q : Matrix (ZMod n) (ZMod n) ℝ}

theorem sum_sum_row (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (i j : ZMod n) (c : ℝ) :
    ∑ u, ∑ v, Q i u * Q j v * c = c := by
  have h : ∑ u, ∑ v, Q i u * Q j v * c = (∑ u, Q i u) * (∑ v, Q j v) * c := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul]
  rw [h, sum_row_of_mem_doublyStochastic hQ, sum_row_of_mem_doublyStochastic hQ]
  ring

theorem sum_sum_col (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) (u v : ZMod n) (c : ℝ) :
    ∑ i, ∑ j, Q i u * Q j v * c = c := by
  have h : ∑ i, ∑ j, Q i u * Q j v * c = (∑ i, Q i u) * (∑ j, Q j v) * c := by
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  rw [h, sum_col_of_mem_doublyStochastic hQ, sum_col_of_mem_doublyStochastic hQ]
  ring

theorem sum4_swap {M : Type*} [AddCommMonoid M] (F : ZMod n → ZMod n → ZMod n → ZMod n → M) :
    ∑ i, ∑ j, ∑ u, ∑ v, F i j u v = ∑ u, ∑ v, ∑ i, ∑ j, F i j u v := by
  calc ∑ i, ∑ j, ∑ u, ∑ v, F i j u v = ∑ i, ∑ u, ∑ j, ∑ v, F i j u v :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ u, ∑ v, ∑ j, F i j u v :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ u, ∑ i, ∑ v, ∑ j, F i j u v := Finset.sum_comm
    _ = ∑ u, ∑ v, ∑ i, ∑ j, F i j u v := Finset.sum_congr rfl fun u _ => Finset.sum_comm

theorem two_le_cost (P : Params n a) (hQ : Q ∈ doublyStochastic ℝ (ZMod n)) :
    2 ≤ cost n a Q := by
  have hA : ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * (aadj n a i j : ℝ) = n * a - (a - 1) := by
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      sum_sum_row hQ i j (aadj n a i j : ℝ)]
    exact_mod_cast sum_aadj P
  have hB : ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * (badj n a u v : ℝ) = n * a - (a + 1) := by
    rw [sum4_swap (fun i j u v => Q i u * Q j v * (badj n a u v : ℝ)),
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
        sum_sum_col hQ u v (badj n a u v : ℝ)]
    exact_mod_cast sum_badj P
  calc (2 : ℝ) = ∑ i, ∑ j, ∑ u, ∑ v, Q i u * Q j v * ((aadj n a i j : ℝ) - badj n a u v) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hA, hB]
        ring
    _ ≤ cost n a Q := by
        unfold cost
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        exact mul_le_mul_of_nonneg_left (le_abs_self _)
          (mul_nonneg (nonneg_of_mem_doublyStochastic hQ) (nonneg_of_mem_doublyStochastic hQ))

end

theorem shift_sum_zero_zero (P : Params n a) :
    ∑ i, ∑ j, |aadj n a i j - badj n a i j| = 2 * n - 2 := by
  have row : ∀ i : ZMod n,
      ∑ j, |aadj n a i j - badj n a i j| = 2 - |fV n a (2 * i + 1) - fV n a (2 * i)| := by
    intro i
    have e : ∀ j, |aadj n a i j - badj n a i j| =
        if i = j then 0 else |fV n a (i + j + 1) - fV n a (i + j)| := by
      intro j; unfold aadj badj abar bbar; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun j _ => e j, sum_ite_eq_zero,
      sum_shift i (fun x => |fV n a (x + 1) - fV n a x|), sum_abs_fV_succ P, ← two_mul]
  rw [Finset.sum_congr rfl fun i _ => row i, Finset.sum_sub_distrib, sum_abs_diag0 P,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem shift_sum_one_one (P : Params n a) :
    ∑ i, ∑ j, |aadj n a i j - badj n a (i + 1) (j + 1)| = 2 * n - 2 := by
  have row : ∀ i : ZMod n, ∑ j, |aadj n a i j - badj n a (i + 1) (j + 1)| =
      2 - |fV n a (2 * i + 2) - fV n a (2 * i + 1)| := by
    intro i
    have e : ∀ j, |aadj n a i j - badj n a (i + 1) (j + 1)| =
        if i = j then 0 else |fV n a (i + 1 + j + 1) - fV n a (i + 1 + j)| := by
      intro j
      unfold aadj badj abar bbar
      by_cases h : i = j
      · simp [h]
      · have h' : i + 1 ≠ j + 1 := fun h' => h (add_right_cancel h')
        simp only [ite_eq_right h, ite_eq_right h']
        rw [show i + 1 + (j + 1) = i + 1 + j + 1 by ring, show i + j + 1 = i + 1 + j by ring,
          abs_sub_comm]
    rw [Finset.sum_congr rfl fun j _ => e j, sum_ite_eq_zero,
      sum_shift (i + 1) (fun x => |fV n a (x + 1) - fV n a x|), sum_abs_fV_succ P,
      show i + 1 + i + 1 = 2 * i + 2 by ring, show i + 1 + i = 2 * i + 1 by ring]
  rw [Finset.sum_congr rfl fun i _ => row i, Finset.sum_sub_distrib, sum_abs_diag1 P,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem shift_sum_zero_one (P : Params n a) :
    ∑ i, ∑ j, |aadj n a i j - badj n a i (j + 1)| = 2 * a := by
  have : Fact (1 < n) := ⟨by have := P.four_le; omega⟩
  have h10 : (1 : ZMod n) ≠ 0 := one_ne_zero
  have row : ∀ i : ZMod n,
      ∑ j, |aadj n a i j - badj n a i (j + 1)| = fV n a (2 * i + 1) + fV n a (2 * i) := by
    intro i
    have e : ∀ j, |aadj n a i j - badj n a i (j + 1)| =
        (if j = i then fV n a (2 * i + 1) else 0) + (if j = i - 1 then fV n a (2 * i) else 0) := by
      intro j
      unfold aadj badj abar bbar
      by_cases h1 : j = i
      · rw [h1]
        have hA : i ≠ i + 1 := fun h => h10 (by linear_combination -h)
        have hB : i ≠ i - 1 := fun h => h10 (by linear_combination h)
        rw [ite_eq_left rfl, ite_eq_right hA, ite_eq_left rfl, ite_eq_right hB, zero_sub, abs_neg,
          add_zero, abs_of_nonneg (fV_nonneg P _), show i + (i + 1) = 2 * i + 1 by ring]
      · by_cases h2 : j = i - 1
        · rw [h2]
          have hA : i ≠ i - 1 := fun h => h10 (by linear_combination h)
          rw [ite_eq_right hA, ite_eq_left (by ring : i = i - 1 + 1), ite_eq_right (Ne.symm hA),
            ite_eq_left rfl, sub_zero, zero_add, abs_of_nonneg (fV_nonneg P _),
            show i + (i - 1) + 1 = 2 * i by ring]
        · have hA : i ≠ j := Ne.symm h1
          have hB : i ≠ j + 1 := fun h => h2 (by rw [h]; ring)
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right h1, ite_eq_right h2,
            show i + (j + 1) = i + j + 1 by ring, sub_self, abs_zero, add_zero]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun i _ => row i, Finset.sum_add_distrib, sum_fV_two_mul_add_one P,
    sum_fV_two_mul P]
  ring

theorem shift_sum_one_zero (P : Params n a) :
    ∑ i, ∑ j, |aadj n a i j - badj n a (i + 1) j| = 2 * a := by
  calc ∑ i, ∑ j, |aadj n a i j - badj n a (i + 1) j|
      = ∑ i, ∑ j, |aadj n a j i - badj n a j (i + 1)| :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [aadj_symm i j, badj_symm (i + 1) j]
    _ = ∑ j, ∑ i, |aadj n a j i - badj n a j (i + 1)| := Finset.sum_comm
    _ = 2 * a := shift_sum_zero_one P

theorem sum_qp (p : ℝ) (i : ZMod n) (F : ZMod n → ℝ) :
    ∑ u, qp n p i u * F u = (1 - p) * F i + p * F (i + 1) := by
  simp [qp, add_mul, ite_mul, Finset.sum_add_distrib]

theorem sum_sum_qp (p : ℝ) (i j : ZMod n) (F : ZMod n → ZMod n → ℝ) :
    ∑ u, ∑ v, qp n p i u * qp n p j v * F u v =
      (1 - p) ^ 2 * F i j + (1 - p) * p * F i (j + 1) + p * (1 - p) * F (i + 1) j
        + p ^ 2 * F (i + 1) (j + 1) := by
  have h1 : ∀ u, ∑ v, qp n p i u * qp n p j v * F u v =
      qp n p i u * ((1 - p) * F u j + p * F u (j + 1)) := by
    intro u
    rw [← sum_qp p j (F u), Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl fun u _ => h1 u,
    sum_qp p i (fun u => (1 - p) * F u j + p * F u (j + 1))]
  ring

theorem cost_qp (P : Params n a) (p : ℝ) :
    cost n a (qp n p) = n + a - 1 + (n - a - 1) * (2 * p - 1) ^ 2 := by
  have h00 : ∑ i, ∑ j, |(aadj n a i j : ℝ) - badj n a i j| = 2 * n - 2 := by
    have := shift_sum_zero_zero P; exact_mod_cast this
  have h01 : ∑ i, ∑ j, |(aadj n a i j : ℝ) - badj n a i (j + 1)| = 2 * a := by
    have := shift_sum_zero_one P; exact_mod_cast this
  have h10 : ∑ i, ∑ j, |(aadj n a i j : ℝ) - badj n a (i + 1) j| = 2 * a := by
    have := shift_sum_one_zero P; exact_mod_cast this
  have h11 : ∑ i, ∑ j, |(aadj n a i j : ℝ) - badj n a (i + 1) (j + 1)| = 2 * n - 2 := by
    have := shift_sum_one_one P; exact_mod_cast this
  unfold cost
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    sum_sum_qp p i j (fun u v => |(aadj n a i j : ℝ) - badj n a u v|)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h00, h01, h10, h11]
  ring

theorem qp_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : qp n p ∈ doublyStochastic ℝ (ZMod n) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i u => ?_, fun i => ?_, fun u => ?_⟩
  · simp only [qp]; split_ifs <;> linarith
  · simpa using sum_qp (n := n) p i (fun _ => 1)
  · simp only [qp]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    have e : ∑ i : ZMod n, (if u = i + 1 then p else 0)
        = ∑ i : ZMod n, (if i = u - 1 then p else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : i = u - 1
      · rw [ite_eq_left (by rw [h]; ring), ite_eq_left h]
      · rw [ite_eq_right (fun h' => h (by rw [h']; ring)), ite_eq_right h]
    rw [e, Finset.sum_ite_eq']
    simp

omit [NeZero n] in
theorem qp_zero : qp n 0 = 1 := by
  ext i u
  simp only [qp, sub_zero, ite_self, add_zero, Matrix.one_apply]
  by_cases h : u = i
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem cost_one (P : Params n a) : cost n a 1 = 2 * n - 2 := by
  rw [← qp_zero, cost_qp P]
  ring

theorem cost_half (P : Params n a) : cost n a (qp n (1 / 2)) = n + a - 1 := by
  rw [cost_qp P]
  ring

end B0035

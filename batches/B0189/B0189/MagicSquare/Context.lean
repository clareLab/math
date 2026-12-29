module

public import B0189.MagicSquare.Idempotents
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace B0189.MagicSquare

abbrev Outcome := Bool × Bool

variable {R : Type} [Ring R]

structure IsContext (p : Outcome → R) (L : R) : Prop where
  total : ∑ i, p i = L
  mul : ∀ i j, p i * p j = if i = j then p i else 0

def part (p : Outcome → R) (f : Outcome → Bool) : R :=
  ∑ i, if f i then p i else 0

def sign (p : Outcome → R) (f : Outcome → Bool) : R :=
  1 - 2 * part p f

variable {p q : Outcome → R} {L : R}

namespace IsContext

theorem mul_total (h : IsContext p L) (i : Outcome) : p i * L = p i := by
  rw [← h.total, Finset.mul_sum]
  simp [h.mul]

theorem total_mul (h : IsContext p L) (i : Outcome) : L * p i = p i := by
  rw [← h.total, Finset.sum_mul]
  simp [h.mul]

theorem part_mul (h : IsContext p L) (f : Outcome → Bool) (i : Outcome) :
    part p f * p i = if f i then p i else 0 := by
  rw [part, Finset.sum_mul, Finset.sum_eq_single i]
  · simp [ite_mul, h.mul]
  · intro j _ hj
    simp [ite_mul, h.mul, hj]
  · simp

theorem part_mul_total (h : IsContext p L) (f : Outcome → Bool) :
    part p f * L = part p f := by
  simp [part, Finset.sum_mul, ite_mul, h.mul_total]

theorem total_mul_part (h : IsContext p L) (f : Outcome → Bool) :
    L * part p f = part p f := by
  simp [part, Finset.mul_sum, mul_ite, h.total_mul]

theorem part_mul_part (h : IsContext p L) (f g : Outcome → Bool) :
    part p f * part p g = part p (fun i => f i && g i) := by
  unfold part at *
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_ite, mul_zero]
  have hi := h.part_mul f i
  unfold part at hi
  rw [hi]
  by_cases hf : f i = true <;> by_cases hg : g i = true <;> simp [hf, hg]

theorem part_eq (h : IsContext p L) (k : IsContext q L) {f g : Outcome → Bool}
    (hz : ∀ i j, f i ≠ g j → p i * q j = 0) : part p f = part q g := by
  calc
    part p f = part p f * L := (h.part_mul_total _).symm
    _ = L * part q g := by
      conv_lhs => rw [← k.total, part, Finset.sum_mul]
      conv_rhs => rw [← h.total, part, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases he : f i = g j
      · simp [he, ite_mul, mul_ite]
      · simp [ite_mul, mul_ite, hz i j he]
    _ = part q g := k.total_mul_part _

theorem sign_mul (h : IsContext p L) (f g : Outcome → Bool) :
    sign p f * sign p g = sign p (fun i => xor (f i) (g i)) := by
  have he : part p (fun i => xor (f i) (g i)) =
      part p f + part p g - 2 * part p (fun i => f i && g i) := by
    simp only [part, two_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hf : f i = true <;> by_cases hg : g i = true <;> simp [hf, hg]
  simp only [sign, he, two_mul, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add,
    h.part_mul_part]
  abel

theorem sign_sq (h : IsContext p L) (f : Outcome → Bool) :
    sign p f * sign p f = 1 := by
  rw [h.sign_mul]
  simp [sign, part]

theorem sign_total (h : IsContext p L) (f : Outcome → Bool) :
    L * sign p f = sign p f * L := by
  simp [sign, two_mul, mul_sub, sub_mul, add_mul, mul_add, h.part_mul_total, h.total_mul_part]

theorem sign_neg (h : IsContext p L) (f : Outcome → Bool) :
    sign p (fun i => !(f i)) = (1 - 2 * L) * sign p f := by
  have he : sign p (fun _ => true) = 1 - 2 * L := by simp [sign, part, h.total]
  rw [← he, h.sign_mul]
  congr 2
  funext i
  cases f i <;> rfl

end IsContext

end B0189.MagicSquare

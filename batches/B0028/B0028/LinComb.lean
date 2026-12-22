module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0028
open Finset
noncomputable section

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

def linComb (w : J → K) (f : J → V) : V := ∑ j, w j • f j

def boolIndicator (s : J → Bool) (j : J) : K := if s j then 1 else 0

def flipAt [DecidableEq J] (j : J) : Equiv.Perm (J → Bool) where
  toFun s i := if i = j then !(s i) else s i
  invFun s i := if i = j then !(s i) else s i
  left_inv s := by funext i; by_cases h : i = j <;> simp [h]
  right_inv s := by funext i; by_cases h : i = j <;> simp [h]

private theorem notMem_or_flipAt [DecidableEq J] (f : J → V) (P : Submodule K V)
    (j : J) (h : f j ∉ P) (s : J → Bool) :
    linComb (boolIndicator (K := K) s) f ∉ P ∨
      linComb (boolIndicator (K := K) (flipAt j s)) f ∉ P := by
  by_contra! hboth
  have hsub := P.sub_mem hboth.1 hboth.2
  rw [linComb, linComb, ← sum_sub_distrib, sum_eq_single j] at hsub
  · cases b : s j <;> simp [flipAt, boolIndicator, b, h] at hsub
  · intro i _ ne
    simp [flipAt, boolIndicator, ne]
  · simp

theorem exists_linComb_notMem_half (s : Finset I) (f : I → J → V) (P : I → Submodule K V)
    (hf : ∀ i ∈ s, ∃ j, f i j ∉ P i) :
    ∃ (w : J → K) (t : Finset I), t ⊆ s ∧ s.card ≤ 2*t.card ∧
      ∀ i ∈ t, linComb w (f i) ∉ P i := by
  classical
  let avoids (i : I) (a : J → Bool) := linComb (boolIndicator (K := K) a) (f i) ∉ P i
  let indic (i : I) (a : J → Bool) : ℕ := if avoids i a then 1 else 0
  let fns := (univ : Finset (J → Bool))
  have one (i : I) (hi : i ∈ s) : fns.card ≤ 2 * ∑ a ∈ fns, indic i a := by
    obtain ⟨j, nz⟩ := hf i hi
    have hsum : (∑ a ∈ fns, indic i (flipAt j a)) = ∑ a ∈ fns, indic i a :=
      Equiv.sum_comp (flipAt j) (indic i)
    rw [two_mul]
    conv_rhs => rhs; rw [← hsum]
    rw [← sum_add_distrib]
    apply (show fns.card = ∑ _a ∈ fns, 1 from by simp).le.trans
    apply sum_le_sum
    intro a _
    have hor : avoids i a ∨ avoids i (flipAt j a) := notMem_or_flipAt _ _ j nz _
    unfold indic
    rcases hor with hy|hy <;> simp [hy]
  have total := sum_le_sum one
  rw [sum_const_nat (fun _ _ => rfl), ← mul_sum, sum_comm] at total
  let avoiders (a : J → Bool) := s.filter (fun i => avoids i a)
  have size (a) : ∑ i ∈ s, indic i a = (avoiders a).card := by simp [avoiders, indic]
  obtain ⟨a, _, hmax⟩ := exists_max_image fns (fun b => (avoiders b).card) univ_nonempty
  refine ⟨boolIndicator a, avoiders a, filter_subset .., ?_, fun i hi => (mem_filter.mp hi).2⟩
  have bound : (∑ b ∈ fns, ∑ i ∈ s, indic i b) ≤ fns.card*(avoiders a).card := by
    simpa only [sum_const_nat (fun _ _ => rfl)] using
      (sum_le_sum (s := fns) (fun b hb => (size b).le.trans (hmax b hb)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < fns.card from card_pos.mpr univ_nonempty)
  exact total.trans ((Nat.mul_le_mul_left 2 bound).trans_eq (by ac_rfl))

end
end B0028

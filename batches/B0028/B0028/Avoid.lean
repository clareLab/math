module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0028
open Finset
noncomputable section

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype J]

def mix (w : J → K) (f : J → V) : V := ∑ j, w j • f j

def zeroOne (s : J → Bool) (j : J) : K := if s j then 1 else 0

def toggle [DecidableEq J] (j : J) : Equiv.Perm (J → Bool) where
  toFun s i := if i = j then !(s i) else s i
  invFun s i := if i = j then !(s i) else s i
  left_inv s := by funext i; by_cases h : i = j <;> simp [h]
  right_inv s := by funext i; by_cases h : i = j <;> simp [h]

private theorem switch [DecidableEq J] (f : J → V) (P : Submodule K V)
    (j : J) (h : f j ∉ P) (s : J → Bool) :
    mix (zeroOne (K := K) s) f ∉ P ∨ mix (zeroOne (K := K) (toggle j s)) f ∉ P := by
  by_contra! both
  have diff := P.sub_mem both.1 both.2
  rw [mix, mix, ← sum_sub_distrib, sum_eq_single j] at diff
  · cases b : s j <;> simp [toggle, zeroOne, b, h] at diff
  · intro i _ ne
    simp [toggle, zeroOne, ne]
  · simp

theorem half_avoid (s : Finset I) (f : I → J → V) (P : I → Submodule K V)
    (live : ∀ i ∈ s, ∃ j, f i j ∉ P i) :
    ∃ (w : J → K) (t : Finset I), t ⊆ s ∧ s.card ≤ 2*t.card ∧
      ∀ i ∈ t, mix w (f i) ∉ P i := by
  classical
  let ok (i : I) (a : J → Bool) := mix (zeroOne (K := K) a) (f i) ∉ P i
  let score (i : I) (a : J → Bool) : ℕ := if ok i a then 1 else 0
  let all := (univ : Finset (J → Bool))
  have one (i : I) (hi : i ∈ s) : all.card ≤ 2 * ∑ a ∈ all, score i a := by
    obtain ⟨j, nz⟩ := live i hi
    have same : (∑ a ∈ all, score i (toggle j a)) = ∑ a ∈ all, score i a :=
      Equiv.sum_comp (toggle j) (score i)
    rw [two_mul]
    conv_rhs => rhs; rw [← same]
    rw [← sum_add_distrib]
    apply (show all.card = ∑ _a ∈ all, 1 from by simp).le.trans
    apply sum_le_sum
    intro a _
    have alt : ok i a ∨ ok i (toggle j a) := switch _ _ j nz _
    unfold score
    rcases alt with yes|yes <;> simp [yes]
  have total := sum_le_sum one
  rw [sum_const_nat (fun _ _ => rfl), ← mul_sum, sum_comm] at total
  let passed (a : J → Bool) := s.filter (fun i => ok i a)
  have size (a) : ∑ i ∈ s, score i a = (passed a).card := by simp [passed, score]
  obtain ⟨a, _, best⟩ := exists_max_image all (fun b => (passed b).card) univ_nonempty
  refine ⟨zeroOne a, passed a, filter_subset .., ?_, fun i hi => (mem_filter.mp hi).2⟩
  have bound : (∑ b ∈ all, ∑ i ∈ s, score i b) ≤ all.card*(passed a).card := by
    simpa only [sum_const_nat (fun _ _ => rfl)] using
      (sum_le_sum (s := all) (fun b hb => (size b).le.trans (best b hb)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < all.card from card_pos.mpr univ_nonempty)
  exact total.trans ((Nat.mul_le_mul_left 2 bound).trans_eq (by ac_rfl))

end
end B0028

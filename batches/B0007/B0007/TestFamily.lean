module

public import B0007.Universal
public import B0007.Statements.Basic
import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

namespace B0007
open Statements

def UniversalOn (tests : Finset Assignment) (N R : ℕ) : Prop :=
  ∀ I : Finset ℕ, (∀ i ∈ I, i < N) → I.card ≤ R →
    ∀ a : Assignment, ∃ b ∈ tests, ∀ i ∈ I, b i = a i

private def asAssignment {N : ℕ} (w : Fin N → ZMod 2) : Assignment :=
  fun i => if h : i < N then decide (w ⟨i, h⟩ = 1) else false

theorem exists_universal_set (N R : ℕ) :
    ∃ tests : Finset Assignment,
      tests.card ≤ (2 * (2 ^ R * N + 1)) ^ 2 ∧ UniversalOn tests N R := by
  classical
  let q := 2 ^ R * N + 1
  let s := q.log2 + 1
  let F := GaloisField 2 s
  let : Fintype F := Fintype.ofFinite F
  have card : Fintype.card F = 2 ^ s :=
    Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 s (Nat.succ_ne_zero _))
  have large : 2 ^ R * N < Fintype.card F := by
    rw [card]
    exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_log2_self (n := q))
  have small : Fintype.card F ≤ 2 * q := by
    rw [card, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.succ_ne_zero _))
  obtain ⟨φ, size, cover⟩ := Universal.exists_universal_vectors large
  let vecs := Universal.testVectors φ N
  refine ⟨vecs.image asAssignment,
    Finset.card_image_le.trans (size.trans (Nat.pow_le_pow_left small 2)), ?_⟩
  intro I bound count a
  obtain ⟨w, hw, ok⟩ := cover I bound count (fun i => if a i then 1 else 0)
  refine ⟨asAssignment w, Finset.mem_image_of_mem _ hw, fun i hi => ?_⟩
  have eq : w ⟨i, bound i hi⟩ = (if a i then 1 else 0) := ok ⟨i, hi⟩
  cases h : a i <;> simp [asAssignment, bound i hi, eq, h]

end B0007

module

public import B0041.Lower.Bound
public import B0065.Statements.Main
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Common

@[expose] public section

namespace B0065

open Finset B0041 B0041.Statements B0065.Statements

variable {X : Type*} {m l : ℕ}

theorem castAdd_lt_castAdd_iff {i j : Fin m} : Fin.castAdd l i < Fin.castAdd l j ↔ i < j :=
  Iff.rfl

theorem torsionCount_append_one (s : Fin m → Equiv.Perm X) (q : Fin l → ℕ) :
    torsionCount q (Fin.append s fun _ : Fin l => (1 : Equiv.Perm X)) = 0 := by
  unfold torsionCount
  have : IsEmpty {p : Fin l × X //
      ((Fin.append s fun _ : Fin l => (1 : Equiv.Perm X)) (Fin.natAdd m p.1) ^ q p.1) p.2 ≠
        p.2} :=
    ⟨fun p => p.2 (by rw [Fin.append_right, one_pow]; rfl)⟩
  exact Nat.card_of_isEmpty

variable [Fintype X] [DecidableEq X]

theorem defectCount_append_one (s : Fin m → Equiv.Perm X) :
    defectCount (Fin.append s fun _ : Fin l => (1 : Equiv.Perm X)) = defectCount s := by
  rw [defectCount_eq_sum, defectCount_eq_sum, Fin.sum_univ_add]
  simp [Fin.sum_univ_add, castAdd_lt_castAdd_iff]

theorem changeCount_castAdd_le (s t : Fin (m + l) → Equiv.Perm X) :
    changeCount (fun i => s (Fin.castAdd l i)) (fun i => t (Fin.castAdd l i)) ≤
      changeCount s t := by
  rw [changeCount_eq_sum, changeCount_eq_sum, Fin.sum_univ_add]
  exact Nat.le_add_right _ _

theorem abelian_group_exponent_optimal : AbelianGroupExponentOptimal := by
  intro m l k hm hk q
  have : NeZero k := ⟨by omega⟩
  obtain ⟨s, hs, hd, hlow⟩ := stability_lower m k hm hk
  refine ⟨Fin.append s fun _ => 1, fun i x => by rw [Fin.append_left]; exact hs i x,
    fun ν => Fin.append_right _ _ ν, ?_, fun t ht => ?_⟩
  · rw [relatorCount, defectCount_append_one, torsionCount_append_one, hd, add_zero]
  · refine (hlow (fun i => t (Fin.castAdd l i)) fun i j => ht.1 _ _).trans ?_
    refine Nat.mul_le_mul_left _ ?_
    simpa only [Fin.append_left] using changeCount_castAdd_le (Fin.append s fun _ : Fin l => 1) t

end B0065

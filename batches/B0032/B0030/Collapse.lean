module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace B0030
open Finset Function

abbrev Levels (I : Type) := I → Bool → ℕ

abbrev Cells (I : Type) := Finset (I × Bool)

variable {I : Type} [DecidableEq I]

def collapse (p : Levels I) (i : I) (b : Bool) : Levels I :=
  update p i (fun _ => p i b)

theorem exists_collapse_agree [Fintype I] (C : Type) [Fintype C] (s : Finset I) :
    ∃ L : ℕ, 0 < L ∧ ∀ f : I → Levels I → C, ∃ p : Levels I,
      (∀ i b, p i b < L) ∧ ∀ i ∈ s, p i false ≠ p i true ∧
        f i (collapse p i false) = f i (collapse p i true) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, fun _ => ⟨fun _ _ => 0, fun _ _ => Nat.zero_lt_one, by simp⟩⟩
  | insert a s outside ih =>
    obtain ⟨l, pos, smaller⟩ := ih
    let Bounded := I → Bool → Fin l
    let n := Fintype.card (Bounded → C) + 1
    refine ⟨max l n, lt_of_lt_of_le pos (le_max_left ..), fun f => ?_⟩
    let colour := fun (x : Fin n) (q : Bounded) =>
      f a (update (fun i b => (q i b).val) a (fun _ => x.val))
    obtain ⟨x, y, diff, same⟩ := Fintype.exists_ne_map_eq_of_card_lt colour
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
    let pair := fun b : Bool => if b then y.val else x.val
    let rest := fun (i : I) (q : Levels I) => f i (update q a pair)
    obtain ⟨q, bound, ok⟩ := smaller rest
    refine ⟨update q a pair, fun i b => ?_, fun i hi => ?_⟩
    · by_cases eq : i = a
      · subst i
        rw [update_self]
        exact lt_of_lt_of_le (by unfold pair; split; exact y.isLt; exact x.isLt)
          (le_max_right ..)
      rw [update_of_ne eq]
      exact lt_of_lt_of_le (bound i b) (le_max_left ..)
    rcases mem_insert.mp hi with rfl | inside
    · have h := congrFun same (fun i b => ⟨q i b, bound i b⟩)
      simp only [collapse, update_self, update_idem]
      exact ⟨fun he => diff (Fin.ext he), h⟩
    have ne : i ≠ a := by rintro rfl; contradiction
    have move (b) : collapse (update q a pair) i b = update (collapse q i b) a pair := by
      unfold collapse
      rw [update_of_ne ne, update_comm ne.symm]
    rw [update_of_ne ne, move, move]
    exact ok i inside

end B0030

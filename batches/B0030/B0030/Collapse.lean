module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace B0030
open Finset Function

abbrev Levels (I : Type) := I → Bool → ℕ

abbrev Cells (I : Type) := Finset (I × Bool)

def towerStep (m c l : ℕ) : ℕ := max l (c ^ (l ^ (2 * m)) + 1)

def towerBound (m c s : ℕ) : ℕ := (towerStep m c)^[s] 1

theorem towerBound_succ (m c s : ℕ) :
    towerBound m c (s + 1) = towerStep m c (towerBound m c s) :=
  iterate_succ_apply' _ _ _

variable {I : Type} [DecidableEq I]

def collapse (p : Levels I) (i : I) (b : Bool) : Levels I :=
  update p i (fun _ => p i b)

theorem collapse_agree [Fintype I] (C : Type) [Fintype C] (s : Finset I) :
    ∀ f : I → Levels I → C, ∃ p : Levels I,
      (∀ i b, p i b < towerBound (Fintype.card I) (Fintype.card C) s.card) ∧ ∀ i ∈ s,
        p i false ≠ p i true ∧ f i (collapse p i false) = f i (collapse p i true) := by
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ _ => 0, fun _ _ => by simp [towerBound], by simp⟩
  | insert a s outside ih =>
    intro f
    rw [card_insert_of_notMem outside, towerBound_succ]
    let l := towerBound (Fintype.card I) (Fintype.card C) s.card
    let n := Fintype.card C ^ (l ^ (2 * Fintype.card I)) + 1
    have count : Fintype.card ((I → Bool → Fin l) → C) < Fintype.card (Fin n) := by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_mul]
      exact Nat.lt_succ_self _
    let color := fun (x : Fin n) (q : I → Bool → Fin l) =>
      f a (update (fun i b => (q i b).val) a (fun _ => x.val))
    obtain ⟨x, y, diff, same⟩ := Fintype.exists_ne_map_eq_of_card_lt color count
    let pair := fun b : Bool => if b then y.val else x.val
    let rest := fun (i : I) (q : Levels I) => f i (update q a pair)
    obtain ⟨q, small, ok⟩ := ih rest
    refine ⟨update q a pair, fun i b => ?_, fun i hi => ?_⟩
    · by_cases eq : i = a
      · subst i
        rw [update_self]
        exact lt_of_lt_of_le (by unfold pair; split; exact y.isLt; exact x.isLt)
          (le_max_right _ _)
      rw [update_of_ne eq]
      exact lt_of_lt_of_le (small i b) (le_max_left _ _)
    rcases mem_insert.mp hi with rfl | inside
    · have h := congrFun same (fun i b => ⟨q i b, small i b⟩)
      simp only [collapse, update_self, update_idem]
      exact ⟨fun he => diff (Fin.ext he), h⟩
    have ne : i ≠ a := by rintro rfl; contradiction
    have move (b) : collapse (update q a pair) i b = update (collapse q i b) a pair := by
      unfold collapse
      rw [update_of_ne ne, update_comm ne.symm]
    rw [update_of_ne ne, move, move]
    exact ok i inside

end B0030

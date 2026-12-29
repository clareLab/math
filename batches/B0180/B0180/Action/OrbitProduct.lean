module

public import B0041.Action.Word
import Mathlib.Tactic.Common

@[expose] public section

open B0041 B0041.Statements

namespace B0180

open Finset

variable {X : Type*} {d : ℕ} (s : Fin d → Equiv.Perm X)

theorem wordPerm_flatMap (l : List (Fin d)) (f : Fin d → List (Fin d × Bool)) :
    wordPerm s (l.flatMap f) = (l.map fun k => wordPerm s (f k)).prod := by
  induction l with
  | nil => rfl
  | cons k l ih => rw [List.flatMap_cons, wordPerm_append, ih, List.map_cons, List.prod_cons]

theorem orbitMap_eq_prod (y : X) (w : Fin d → ℤ) :
    orbitMap s y w = ((List.finRange d).map fun k => s k ^ w k).prod y := by
  unfold orbitMap canon
  rw [wordPerm_flatMap]
  simp only [wordPerm_blk]

def orbitMapSuffix (y : X) (w : Fin d → ℤ) (t : ℕ) : X :=
  (((List.finRange d).map fun k => s k ^ w k).drop (d - t)).prod y

theorem orbitMapSuffix_zero (y : X) (w : Fin d → ℤ) : orbitMapSuffix s y w 0 = y := by
  unfold orbitMapSuffix
  rw [Nat.sub_zero, List.drop_eq_nil_of_le (by simp)]
  rfl

theorem orbitMapSuffix_succ (y : X) (w : Fin d → ℤ) {t : ℕ} (ht : t < d) :
    orbitMapSuffix s y w (t + 1) =
      (s ⟨d - 1 - t, by omega⟩ ^ w ⟨d - 1 - t, by omega⟩) (orbitMapSuffix s y w t) := by
  unfold orbitMapSuffix
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  rw [show d - (t + 1) + 1 = d - t by omega, List.prod_cons, Equiv.Perm.mul_apply]
  congr 2
  simp [show d - (t + 1) = d - 1 - t by omega]

theorem orbitMapSuffix_dim (y : X) (w : Fin d → ℤ) : orbitMapSuffix s y w d = orbitMap s y w := by
  unfold orbitMapSuffix
  rw [Nat.sub_self, List.drop_zero, orbitMap_eq_prod]

theorem zpow_apply_eq_iterate (k : Fin d) (m : ℤ) (y : X) :
    (s k ^ m) y = (letter s (k, decide (0 ≤ m)))^[m.natAbs] y := by
  rw [← wordPerm_blk, Equiv.Perm.iterate_eq_pow]
  simp [wordPerm, blk, List.prod_replicate]

end B0180

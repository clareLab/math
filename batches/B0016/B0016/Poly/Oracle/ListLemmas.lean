module

public import B0016.Poly.Oracle.OracleSem
public import B0016.Defs.Vec

@[expose] public section

namespace B0016.Poly

open B0016.Statements B0016

section Lists

theorem flatMap_range_getD {α : Type} (l : List α) (d : α) (f : α → List ℕ) :
    (List.range l.length).flatMap (fun e => f (l.getD e d)) = l.flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.getD_cons_zero, List.getD_cons_succ, ih, List.flatMap_cons]

theorem sum_range_getD {α : Type} (l : List α) (d : α) (f : α → ℕ) :
    ((List.range l.length).map (fun e => f (l.getD e d))).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [List.sum_cons, List.getD_cons_zero, Function.comp_def, List.getD_cons_succ,
        ih, List.map_cons]

end Lists

end B0016.Poly

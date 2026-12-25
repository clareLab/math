module

public import B0073.Code.Scalars

@[expose] public section

namespace B0126

open B0073 B0073.Network

namespace Network

variable {N : B0073.Network} {F J : Type*}

theorem load_flatMap {α : Type*} (g : α → List (N.Transmission F J)) (L : List α) (e : N.E) :
    N.load (L.flatMap g) e = (L.map fun a => N.load (g a) e).sum := by
  induction L with
  | nil => simp [load]
  | cons a L ih => rw [List.flatMap_cons, load_append, ih, List.map_cons, List.sum_cons]

theorem load_eq_sum (l : List (N.Transmission F J)) (e : N.E) :
    N.load l e = (l.map fun t => if t.edge = e then 1 else 0).sum := by
  induction l with
  | nil => simp [load]
  | cons t l ih => rw [load_cons, ih, List.map_cons, List.sum_cons, add_comm]

theorem load_map_toList {α : Type*} (s : Finset α) (g : α → N.Transmission F J) (e : N.E) :
    N.load (s.toList.map g) e = (s.filter fun a => (g a).edge = e).card := by
  rw [load_eq_sum, List.map_map, Finset.sum_map_toList, Finset.card_filter]
  rfl

end Network

end B0126

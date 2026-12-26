module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0140

def hammingDistance {ι : Type} [Fintype ι] (x x' : ι → Bool) : ℕ :=
  ∑ i, if x i = x' i then 0 else 1

def bipartiteDistance (q q' : Fin 5) : ℕ :=
  if q = q' then 0 else if (q = 0 ∨ q = 4) ↔ (q' = 0 ∨ q' = 4) then 2 else 1

def initialCell (x : Fin 3 → Bool) : Fin 5 × Bool :=
  (if (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2) then 0
    else if x 0 then 1 else if x 1 then 2 else if x 2 then 3 else 4, x 0 && x 1 && x 2)

def stepCell (q : Fin 5) (u : Fin 2 → Bool) : Fin 5 × (Fin 2 → Bool) :=
  match q.val, u 1, u 0 with
  | 0, false, false => (1, ![true, false])
  | 0, false, true => (0, ![true, false])
  | 0, true, false => (0, ![true, false])
  | 0, true, true => (0, ![true, true])
  | 1, false, false => (1, ![false, false])
  | 1, false, true => (1, ![true, false])
  | 1, true, false => (0, ![false, false])
  | 1, true, true => (0, ![true, false])
  | 2, false, false => (4, ![true, false])
  | 2, false, true => (2, ![true, false])
  | 2, true, false => (2, ![true, false])
  | 2, true, true => (2, ![true, true])
  | 3, false, false => (4, ![true, false])
  | 3, false, true => (3, ![true, false])
  | 3, true, false => (2, ![true, false])
  | 3, true, true => (0, ![true, false])
  | _, false, false => (4, ![false, false])
  | _, false, true => (4, ![true, false])
  | _, true, false => (2, ![false, false])
  | _, true, true => (2, ![true, false])

theorem initialCell_contraction : ∀ x x' : Fin 3 → Bool,
    bipartiteDistance (initialCell x).1 (initialCell x').1 +
      (if (initialCell x).2 = (initialCell x').2 then 0 else 1) ≤ hammingDistance x x' := by
  decide +kernel

theorem stepCell_contraction : ∀ (q q' : Fin 5) (u u' : Fin 2 → Bool),
    bipartiteDistance (stepCell q u).1 (stepCell q' u').1 +
      hammingDistance (stepCell q u).2 (stepCell q' u').2 ≤
        bipartiteDistance q q' + hammingDistance u u' := by
  decide +kernel

theorem hammingDistance_triangle {ι : Type} [Fintype ι] (x y z : ι → Bool) :
    hammingDistance x z ≤ hammingDistance x y + hammingDistance y z := by
  unfold hammingDistance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  cases x i <;> cases y i <;> cases z i <;> simp

theorem hammingDistance_comm {ι : Type} [Fintype ι] (x y : ι → Bool) :
    hammingDistance x y = hammingDistance y x := by
  unfold hammingDistance
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp

end B0140

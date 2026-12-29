module

public import B0177.Relation.Category
public import B0177.Rank.Minimal
public import Mathlib.Data.Matrix.Basis

@[expose] public noncomputable section

namespace B0177

open Matrix PPFormula

universe u

variable {R : Type u} [Ring R] (r : SylvesterRank R)

abbrev EndRing : Type u := RelationHom r Unit Unit

namespace RelationHom

instance : Ring (EndRing r) where
  __ := (inferInstance : AddCommGroup (RelationHom r Unit Unit))
  mul x y := comp r x y
  one := identity r
  mul_assoc := comp_assoc r
  one_mul := id_comp r
  mul_one := comp_id r
  left_distrib := comp_add r
  right_distrib := add_comp r
  zero_mul := zero_comp r
  mul_zero := comp_zero r

theorem mul_def (x y : EndRing r) : x * y = comp r x y := rfl

theorem one_def : (1 : EndRing r) = identity r := rfl

theorem of_unit_one : (Matrix.of fun _ _ => (1 : R) : Matrix Unit Unit R) = 1 := by
  ext i j
  simp

theorem of_unit_mul (a b : R) :
    (Matrix.of fun _ _ => a * b : Matrix Unit Unit R) =
      (Matrix.of fun _ _ => a) * (Matrix.of fun _ _ => b) := by
  ext i j
  simp [Matrix.mul_apply]

theorem of_unit_add (a b : R) :
    (Matrix.of fun _ _ => a + b : Matrix Unit Unit R) =
      (Matrix.of fun _ _ => a) + (Matrix.of fun _ _ => b) := by
  ext i j
  simp

theorem of_unit_zero : (Matrix.of fun _ _ => (0 : R) : Matrix Unit Unit R) = 0 := by
  ext i j
  simp

theorem single_unit_one : (single () () (1 : R) : Matrix Unit Unit R) = 1 := by
  ext i j
  simp [single]

def scalar : R →+* EndRing r where
  toFun a := graph r (Matrix.of fun _ _ => a)
  map_one' := by rw [of_unit_one, graph_one, one_def]
  map_mul' a b := by rw [of_unit_mul, graph_mul, mul_def]
  map_zero' := by rw [of_unit_zero, graph_zero]
  map_add' a b := by rw [of_unit_add, graph_add]

theorem scalar_apply (a : R) : scalar r a = graph r (Matrix.of fun _ _ => a) := rfl

variable {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [DecidableEq ι'] [DecidableEq κ']

def assemble (X : Matrix ι κ (EndRing r)) : RelationHom r κ ι :=
  ∑ i, ∑ j, comp r (graph r (single i () (1 : R))) (comp r (X i j) (graph r (single () j (1 : R))))

theorem graph_single_comp_graph_single (j k : κ) :
    comp r (graph r (single () j (1 : R))) (graph r (single k () (1 : R))) =
      if j = k then identity r else 0 := by
  rw [← graph_mul]
  split_ifs with h
  · subst h
    rw [single_mul_single_same, mul_one, single_unit_one, graph_one]
  · rw [single_mul_single_of_ne (c := (1 : R)) (h := h), graph_zero]

theorem assemble_map (P : Matrix ι κ R) : assemble r (P.map (scalar r)) = graph r P := by
  simp only [assemble, Matrix.map_apply, scalar_apply]
  simp only [← graph_mul, ← graph_sum]
  congr 1
  conv_rhs => rw [matrix_eq_sum_single P]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.mul_assoc, single_mul_mul_single]
  simp

theorem assemble_zero : assemble r (0 : Matrix ι κ (EndRing r)) = 0 := by
  simp [assemble, zero_comp, comp_zero]

theorem assemble_add (X Y : Matrix ι κ (EndRing r)) :
    assemble r (X + Y) = assemble r X + assemble r Y := by
  simp only [assemble, Matrix.add_apply, add_comp, comp_add, Finset.sum_add_distrib]

theorem graph_row_comp_assemble (Y : Matrix κ μ (EndRing r)) (j : κ) :
    comp r (graph r (single () j (1 : R))) (assemble r Y) =
      ∑ l, comp r (Y j l) (graph r (single () l (1 : R))) := by
  rw [assemble, comp_sum, Finset.sum_eq_single j]
  · rw [comp_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← comp_assoc, graph_single_comp_graph_single, ite_eq_left rfl, id_comp]
  · intro k _ hk
    rw [comp_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← comp_assoc, graph_single_comp_graph_single, ite_eq_right (Ne.symm hk), zero_comp]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem assemble_mul (X : Matrix ι κ (EndRing r)) (Y : Matrix κ μ (EndRing r)) :
    assemble r (X * Y) = comp r (assemble r X) (assemble r Y) := by
  calc assemble r (X * Y) = ∑ i, ∑ l, ∑ j, comp r (graph r (single i () (1 : R)))
        (comp r (X i j) (comp r (Y j l) (graph r (single () l (1 : R))))) := by
        simp only [assemble, Matrix.mul_apply, mul_def, sum_comp, comp_sum, comp_assoc]
    _ = ∑ i, ∑ j, ∑ l, comp r (graph r (single i () (1 : R)))
        (comp r (X i j) (comp r (Y j l) (graph r (single () l (1 : R))))) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = comp r (assemble r X) (assemble r Y) := by
        rw [assemble, sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sum_comp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [comp_assoc, comp_assoc, graph_row_comp_assemble, comp_sum, comp_sum]

theorem assemble_unit (Y : Matrix Unit Unit (EndRing r)) : assemble r Y = Y () () := by
  simp [assemble, single_unit_one, graph_one, id_comp, comp_id]

theorem map_single_one {α' β' : Type} [DecidableEq α'] [DecidableEq β'] (i : α') (j : β') :
    (single i j (1 : R)).map (scalar r) = single i j 1 := by
  ext a b
  simp only [Matrix.map_apply, single, of_apply]
  split_ifs <;> simp

theorem entry_eq (X : Matrix ι κ (EndRing r)) (i : ι) (j : κ) :
    X i j = comp r (graph r (single () i (1 : R))) (comp r (assemble r X)
      (graph r (single j () (1 : R)))) := by
  rw [← assemble_map r (single () i (1 : R)), ← assemble_map r (single j () (1 : R)),
    ← assemble_mul, ← assemble_mul, assemble_unit, map_single_one, map_single_one,
    ← Matrix.mul_assoc, single_mul_mul_single, one_mul, mul_one]
  simp [single]

theorem assemble_mul_map (P : Matrix ι' ι R) (X : Matrix ι κ (EndRing r)) (Q : Matrix κ κ' R) :
    assemble r (P.map (scalar r) * X * Q.map (scalar r)) =
      comp r (graph r P) (comp r (assemble r X) (graph r Q)) := by
  rw [assemble_mul, assemble_mul, assemble_map, assemble_map, comp_assoc]

theorem rank_comp_graph_of_inverse (T : RelationHom r κ ι) (P : Matrix ι' ι R)
    (P' : Matrix ι ι' R) (Q : Matrix κ κ' R) (Q' : Matrix κ' κ R) (hP : P' * P = 1)
    (hQ : Q * Q' = 1) : rank r (comp r (graph r P) (comp r T (graph r Q))) = rank r T := by
  refine le_antisymm ((rank_comp_le_right r _ _).trans (rank_comp_le_left r _ _)) ?_
  have h : T = comp r (graph r P') (comp r (comp r (graph r P) (comp r T (graph r Q)))
      (graph r Q')) := by
    rw [comp_assoc, ← comp_assoc r (graph r P'), ← graph_mul, hP, graph_one, id_comp,
      comp_assoc, ← graph_mul, hQ, graph_one, comp_id]
  calc rank r T = rank r (comp r (graph r P') (comp r (comp r (graph r P)
        (comp r T (graph r Q))) (graph r Q'))) := by rw [← h]
    _ ≤ rank r (comp r (graph r P) (comp r T (graph r Q))) :=
      (rank_comp_le_right r _ _).trans (rank_comp_le_left r _ _)

end RelationHom

end B0177

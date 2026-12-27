module

public import B0074.NearAdditive.Main

@[expose] public section

namespace B0160

open B0074 B0074.Statements

def orientation : Fin (9 + 9 + 6) → Bool := fun g => 9 ≤ g.val && g.val < 21

def prismMatrix : Matrix (Fin (6 + 6)) (Fin (9 + 9 + 6)) ℤ :=
  prismIncidence k33Tail k33Head orientation

def inEdge : Fin 2 → Fin (6 + 6) → Fin (9 + 9 + 6) :=
  ![![3, 4, 5, 0, 1, 2, 9, 10, 11, 14, 12, 13], ![18, 19, 20, 7, 8, 6, 15, 16, 17, 21, 22, 23]]

def outEdge : Fin 2 → Fin (6 + 6) → Fin (9 + 9 + 6) :=
  ![![0, 1, 2, 5, 3, 4, 12, 13, 14, 9, 10, 11], ![6, 7, 8, 21, 22, 23, 18, 19, 20, 16, 17, 15]]

def edgesAt (v : Fin (6 + 6)) : List (Fin (9 + 9 + 6)) :=
  [inEdge 0 v, inEdge 1 v, outEdge 0 v, outEdge 1 v]

def cycleEdges : Fin 9 → List (Fin (9 + 9 + 6)) :=
  ![[0, 5, 8, 3], [1, 3, 6, 4], [2, 4, 7, 5], [12, 10, 13, 15], [9, 12, 17, 14], [11, 14, 16, 13],
    [0, 21, 9, 18], [1, 22, 10, 19], [2, 23, 11, 20]]

theorem prismMatrix_inEdge : ∀ i v, prismMatrix v (inEdge i v) = 1 := by
  unfold prismMatrix
  decide

theorem prismMatrix_outEdge : ∀ i v, prismMatrix v (outEdge i v) = -1 := by
  unfold prismMatrix
  decide

theorem all_edgesAt_or_prismMatrix_eq_zero : ∀ v, (List.finRange (9 + 9 + 6)).all
    (fun g => (edgesAt v).contains g || prismMatrix v g == 0) = true := by
  unfold prismMatrix
  decide

theorem prismMatrix_eq_zero (v : Fin (6 + 6)) (g : Fin (9 + 9 + 6)) (hg : g ∉ edgesAt v) :
    prismMatrix v g = 0 := by
  have h := List.all_eq_true.1 (all_edgesAt_or_prismMatrix_eq_zero v) g (List.mem_finRange g)
  simpa [hg] using h

theorem perm_edgesAt : ∀ v, (List.finRange (9 + 9 + 6)).Perm
    (edgesAt v ++ (List.finRange (9 + 9 + 6)).filter fun g => g ∉ edgesAt v) := by
  decide

theorem inEdge_bijective : Function.Bijective fun p : Fin 2 × Fin (6 + 6) => inEdge p.1 p.2 := by
  decide

theorem outEdge_bijective :
    Function.Bijective fun p : Fin 2 × Fin (6 + 6) => outEdge p.1 p.2 := by
  decide

theorem count_cycleEdges_balanced : ∀ κ v,
    (cycleEdges κ).count (inEdge 0 v) + (cycleEdges κ).count (inEdge 1 v) =
      (cycleEdges κ).count (outEdge 0 v) + (cycleEdges κ).count (outEdge 1 v) := by
  decide

theorem inEdge_separated : ∀ v, ∃ κ κ', (cycleEdges κ).count (inEdge 0 v) = 1 ∧
    (cycleEdges κ).count (inEdge 1 v) = 0 ∧ (cycleEdges κ').count (inEdge 0 v) = 0 ∧
      (cycleEdges κ').count (inEdge 1 v) = 1 := by
  decide

theorem outEdge_separated : ∀ v, ∃ κ κ', (cycleEdges κ).count (outEdge 0 v) = 1 ∧
    (cycleEdges κ).count (outEdge 1 v) = 0 ∧ (cycleEdges κ').count (outEdge 0 v) = 0 ∧
      (cycleEdges κ').count (outEdge 1 v) = 1 := by
  decide

theorem sum_inEdge {M : Type*} [AddCommMonoid M] (Φ : Fin (9 + 9 + 6) → M) :
    ∑ v, (Φ (inEdge 0 v) + Φ (inEdge 1 v)) = ∑ g, Φ g := by
  rw [← Fintype.sum_bijective _ inEdge_bijective (fun p => Φ (inEdge p.1 p.2)) Φ fun _ => rfl,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

theorem sum_outEdge {M : Type*} [AddCommMonoid M] (Φ : Fin (9 + 9 + 6) → M) :
    ∑ v, (Φ (outEdge 0 v) + Φ (outEdge 1 v)) = ∑ g, Φ g := by
  rw [← Fintype.sum_bijective _ outEdge_bijective (fun p => Φ (outEdge p.1 p.2)) Φ fun _ => rfl,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

def circulation {A : Type*} [AddCommMonoid A] (ω : Fin 9 → A) (g : Fin (9 + 9 + 6)) : A :=
  ∑ κ, (cycleEdges κ).count g • ω κ

theorem circulation_balanced {A : Type*} [AddCommMonoid A] (ω : Fin 9 → A) (v : Fin (6 + 6)) :
    circulation ω (inEdge 0 v) + circulation ω (inEdge 1 v) =
      circulation ω (outEdge 0 v) + circulation ω (outEdge 1 v) := by
  simp only [circulation, ← Finset.sum_add_distrib, ← add_smul, count_cycleEdges_balanced]

end B0160

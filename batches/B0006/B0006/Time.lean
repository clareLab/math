module

public import B0006.PathGrid

@[expose] public section

namespace B0006
open Finset Statements

namespace PathGrid

variable (p : PathGrid) {E W : Finset Nat} {s t : Nat}

theorem closed_cross (h : ParentClosed p.graph E W) (j : Nat) (endCross : p.crossSink j ∈ E)
    (fresh : j ∉ W.image index) (i : Nat) (hi : i < p.r) : crossNode j i ∈ E := by
  refine Nat.decreasingInduction' (motive := fun a => crossNode j a ∈ E)
    ?_ (Nat.le_sub_one_of_lt hi) endCross
  intro a _ _ next
  have edge : crossNode j a ∈ p.parents (crossNode j (a+1)) := by
    rw [parents_crossNode]
    exact mem_insert_of_mem (by simp [crossPred])
  refine (mem_union.mp (h _ next edge)).resolve_right ?_
  intro hw
  exact fresh (by simpa [crossNode] using mem_image_of_mem index hw)

theorem closed_path (h : ParentClosed p.graph E W) (i : Nat) (endPath : p.pathSink i ∈ E)
    (fresh : i ∉ W.image index) (j : Nat) (hj : j < p.b) : pathNode i j ∈ E := by
  refine Nat.decreasingInduction' (motive := fun a => pathNode i a ∈ E)
    ?_ (Nat.le_sub_one_of_lt hj) endPath
  intro a _ _ next
  have edge : pathNode i a ∈ p.parents (pathNode i (a+1)) := by simp [parents_pathNode]
  refine (mem_union.mp (h _ next edge)).resolve_right ?_
  intro hw
  exact fresh (by simpa [pathNode] using mem_image_of_mem index hw)

theorem forced (E : Finset Nat) (hit : p.graph.target ∈ E) (h : ParentClosed p.graph E ∅) :
    p.crossSinks ⊆ E := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  refine Nat.decreasingInduction' (motive := fun a => p.crossSink a ∈ E)
    ?_ (Nat.le_sub_one_of_lt (mem_range.mp hj)) hit
  intro a _ _ next
  have first := p.closed_cross h (a+1) next (by simp) 0 p.r_pos
  have edge : p.crossSink a ∈ p.parents (crossNode (a+1) 0) := by
    simp [parents_crossNode, crossPred]
  exact (mem_union.mp (h _ first edge)).resolve_right (notMem_empty _)

theorem card_le_of_crossSink (h : ParentClosed p.graph E W) (j : Nat) (endCross : p.crossSink j ∈ E)
    (fresh : j ∉ W.image index) (hw : W.card ≤ 2*s) :
    (p.r - 2*s) * p.b ≤ E.card := by
  let I := range p.r \ W.image index
  have many : p.r - 2*s ≤ I.card := by
    have le := le_card_sdiff (W.image index) (range p.r)
    rw [card_range] at le
    have cap : (W.image index).card ≤ 2*s := card_image_le.trans hw
    exact (Nat.sub_le_sub_left cap p.r).trans le
  have sub : rectangle 0 I p.b ⊆ E := by
    intro v hv
    obtain ⟨i, hi, k, hk, rfl⟩ := mem_rectangle.mp hv
    obtain ⟨valid, free⟩ := mem_sdiff.mp hi
    have top := p.closed_cross h j endCross fresh i (mem_range.mp valid)
    have edge : p.pathSink i ∈ p.parents (crossNode j i) := by
      rw [parents_crossNode]; exact mem_insert_self ..
    have bottom := (mem_union.mp (h _ top edge)).resolve_right
      (fun he => free (by simpa [pathSink, pathNode] using mem_image_of_mem index he))
    exact p.closed_path h i bottom free k hk
  exact (Nat.mul_le_mul_right _ many).trans (by rw [← rect_card 0 I p.b]; exact card_le_card sub)

theorem short_phase (E W : Finset Nat) (wide : 2*s < p.r)
    (small : E.card ≤ (p.r - 2*s) * p.b - 1) (hw : W.card ≤ 2*s)
    (h : ParentClosed p.graph E W) : (p.crossSinks ∩ E).card ≤ 2*s := by
  have sub : p.crossSinks ∩ E ⊆ (W.image index).image p.crossSink := by
    intro v hv
    obtain ⟨mark, seen⟩ := mem_inter.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp mark
    apply mem_image_of_mem
    by_contra free
    have := p.card_le_of_crossSink h j seen free hw
    have := Nat.mul_pos (Nat.sub_pos_of_lt wide) p.b_pos
    omega
  exact (card_le_card sub).trans (card_image_le.trans (card_image_le.trans hw))

theorem time_lower (run : Complete p.graph s t) (wide : 2*s < p.r)
    (q : Nat) (many : q * (2*s) < p.h) :
    q * ((p.r - 2*s) * p.b - 1) < t := by
  by_contra! short
  have cap := phase_bound p.graph s _ _ p.crossSinks p.forced
    (fun E W => p.short_phase E W wide) q t run short
  rw [card_crossSinks] at cap
  exact many.not_ge cap

end PathGrid

def pathGridOf (s n : Nat) : PathGrid where
  r := 2*s+1
  b := n+1
  h := n*(2*s)+1
  r_pos := Nat.succ_pos _
  b_pos := Nat.succ_pos _
  h_pos := Nat.succ_pos _

theorem quadratic_lower (s n t : Nat) (h : Complete (pathGridOf s n).graph s t) : n*n < t := by
  have le := (pathGridOf s n).time_lower h (by exact Nat.lt_succ_self _) n (Nat.lt_succ_self _)
  simpa [pathGridOf] using le

theorem linear_size (s n : Nat) :
    (pathGridOf s n).graph.vertices.card ≤ ((2*s+1) + (2*s+1)*(2*s+1)) * (n+1) := by
  change (pathGridOf s n).vertices.card ≤ _
  rw [PathGrid.size, Nat.add_mul]
  simp only [pathGridOf]
  refine Nat.add_le_add_left ?_ _
  rw [Nat.mul_comm (n*(2*s)+1), Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm n]
  omega

end B0006

module

public import B0006.Chains

@[expose] public section

namespace B0006
open Finset Statements

namespace Shape

variable (p : Shape) {E W : Finset Nat} {s t : Nat}

theorem closed_row (h : Frontier p.graph E W) (j : Nat) (endRow : p.last j ∈ E)
    (fresh : j ∉ W.image index) (i : Nat) (hi : i < p.r) : high j i ∈ E := by
  refine Nat.decreasingInduction' (motive := fun a => high j a ∈ E)
    ?_ (Nat.le_sub_one_of_lt hi) endRow
  intro a _ _ next
  have edge : high j a ∈ p.parents (high j (a+1)) := by
    rw [parents_high]
    exact mem_insert_of_mem (by simp [prior])
  refine (mem_union.mp (h _ next edge)).resolve_right ?_
  intro hw
  exact fresh (by simpa [high] using mem_image_of_mem index hw)

theorem closed_leg (h : Frontier p.graph E W) (i : Nat) (endLeg : p.anchor i ∈ E)
    (fresh : i ∉ W.image index) (j : Nat) (hj : j < p.b) : low i j ∈ E := by
  refine Nat.decreasingInduction' (motive := fun a => low i a ∈ E)
    ?_ (Nat.le_sub_one_of_lt hj) endLeg
  intro a _ _ next
  have edge : low i a ∈ p.parents (low i (a+1)) := by simp [parents_low]
  refine (mem_union.mp (h _ next edge)).resolve_right ?_
  intro hw
  exact fresh (by simpa [low] using mem_image_of_mem index hw)

theorem forced (E : Finset Nat) (hit : p.graph.target ∈ E) (h : Frontier p.graph E ∅) :
    p.marks ⊆ E := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
  refine Nat.decreasingInduction' (motive := fun a => p.last a ∈ E)
    ?_ (Nat.le_sub_one_of_lt (mem_range.mp hj)) hit
  intro a _ _ next
  have first := p.closed_row h (a+1) next (by simp) 0 p.cols
  have edge : p.last a ∈ p.parents (high (a+1) 0) := by simp [parents_high, prior]
  exact (mem_union.mp (h _ first edge)).resolve_right (notMem_empty _)

theorem row_cost (h : Frontier p.graph E W) (j : Nat) (endRow : p.last j ∈ E)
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
    have top := p.closed_row h j endRow fresh i (mem_range.mp valid)
    have edge : p.anchor i ∈ p.parents (high j i) := by rw [parents_high]; exact mem_insert_self ..
    have bottom := (mem_union.mp (h _ top edge)).resolve_right
      (fun he => free (by simpa [anchor, low] using mem_image_of_mem index he))
    exact p.closed_leg h i bottom free k hk
  exact (Nat.mul_le_mul_right _ many).trans (by rw [← rect_card 0 I p.b]; exact card_le_card sub)

theorem short_phase (E W : Finset Nat) (wide : 2*s < p.r)
    (small : E.card ≤ (p.r - 2*s) * p.b - 1) (hw : W.card ≤ 2*s)
    (h : Frontier p.graph E W) : (p.marks ∩ E).card ≤ 2*s := by
  have sub : p.marks ∩ E ⊆ (W.image index).image p.last := by
    intro v hv
    obtain ⟨mark, seen⟩ := mem_inter.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp mark
    apply mem_image_of_mem
    by_contra free
    have := p.row_cost h j seen free hw
    have := Nat.mul_pos (Nat.sub_pos_of_lt wide) p.depth
    omega
  exact (card_le_card sub).trans (card_image_le.trans (card_image_le.trans hw))

theorem time_lower (run : Complete p.graph s t) (wide : 2*s < p.r)
    (q : Nat) (many : q * (2*s) < p.h) :
    q * ((p.r - 2*s) * p.b - 1) < t := by
  by_contra! short
  have cap := phase_bound p.graph s _ _ p.marks p.forced
    (fun E W => p.short_phase E W wide) q t run short
  rw [marks_card] at cap
  exact many.not_ge cap

end Shape

def instanceAt (s n : Nat) : Shape where
  r := 2*s+1
  b := n+1
  h := n*(2*s)+1
  cols := Nat.succ_pos _
  depth := Nat.succ_pos _
  rows := Nat.succ_pos _

theorem quadratic (s n t : Nat) (h : Complete (instanceAt s n).graph s t) : n*n < t := by
  have le := (instanceAt s n).time_lower h (by exact Nat.lt_succ_self _) n (Nat.lt_succ_self _)
  simpa [instanceAt] using le

theorem linear_size (s n : Nat) :
    (instanceAt s n).graph.vertices.card ≤ ((2*s+1) + (2*s+1)*(2*s+1)) * (n+1) := by
  change (instanceAt s n).vertices.card ≤ _
  rw [Shape.size, Nat.add_mul]
  simp only [instanceAt]
  refine Nat.add_le_add_left ?_ _
  rw [Nat.mul_comm (n*(2*s)+1), Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_succ, Nat.add_mul, Nat.one_mul, Nat.mul_comm n]
  omega

end B0006

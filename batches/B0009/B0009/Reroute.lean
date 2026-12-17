module

public import B0009.DownloadWindow

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Cost
open Finset Resolution Replay

def testRow (j : Nat) : Assignment := fun v =>
  decide (v.unpair.1 ≠ 1 ∨ index v < j)

def route (j i z : Nat) : Assignment := fun v =>
  if v.unpair.1 = 0 then decide (index v ≠ i ∨ offset v < z)
  else if v.unpair.1 = 1 then decide (index v < j ∨ (index v = j ∧ offset v < i))
  else true

variable {p : Shape} {j i z x y : Nat}

theorem agrees {v : Nat} (hi : index v ≠ i) (hj : index v ≠ j) :
    route j i z v = testRow j v := by
  by_cases zero : v.unpair.1 = 0
  · simp [route, testRow, zero, hi]
  by_cases one : v.unpair.1 = 1
  · simp [route, testRow, one, hj]
  simp [route, testRow, zero, one]

@[simp] theorem low_route :
    route j i z (low x y) = true ↔ x ≠ i ∨ y < z := by
  simp [route, index, offset, low, node]

@[simp] theorem high_route :
    route j i z (high x y) = true ↔ x < j ∨ x = j ∧ y < i := by
  simp [route, index, offset, high, node]

theorem false_target (hj : j < p.h) (hi : i < p.r) :
    route j i z p.graph.target = false := by
  apply Bool.eq_false_iff.mpr
  change ¬route j i z (high (p.h-1) (p.r-1)) = true
  rw [high_route]
  omega

theorem routed (hi : i < p.r) (hz : z < p.b)
    {v : Nat} (hv : v ∈ p.vertices) (other : v ≠ low i z) :
    Hit raw (route j i z) (axiomAt p.graph v) := by
  apply Batch.conditional_iff.mpr
  change (∀ u ∈ p.parents v, route j i z u = true) → _
  rcases mem_union.mp hv with leg | path
  · obtain ⟨x, _, y, _, rfl⟩ := mem_rectangle.mp leg
    intro ok
    rw [low_route]
    by_cases same : x = i
    · subst x
      have ne : y ≠ z := fun eq => other (by rw [eq])
      right
      by_contra! h
      have ready := ok (low i (y-1)) (by simp [Shape.parents_low, show y ≠ 0 by omega])
      rw [low_route] at ready
      omega
    exact .inl same
  · obtain ⟨x, _, y, _, rfl⟩ := mem_rectangle.mp path
    intro ok
    rw [high_route]
    rw [Shape.parents_high] at ok
    have away := ok (p.anchor y) (mem_insert_self ..)
    rw [Shape.anchor, low_route] at away
    have neq : y ≠ i := by omega
    by_cases hy : y = 0
    · subst y
      by_cases hx : x = 0
      · omega
      have pre := ok (p.last (x-1)) (mem_insert_of_mem (by simp [Shape.prior, hx]))
      rw [Shape.last, high_route] at pre
      omega
    have pre := ok (high x (y-1)) (mem_insert_of_mem (by simp [Shape.prior, hy]))
    rw [high_route] at pre
    omega

noncomputable def boundary (p : Shape) (k : Nat) (D : Family) :=
  blocks (projection D (xorRead (bits k)) (names p))

variable {D E : Family} {k d : Nat} {a b : Assignment}

theorem change_labels (ok : live p k D a) (agree : ∀ i ∈ boundary p k D, b i = a i) :
    live p k D b := by
  obtain ⟨x, hx, eq⟩ := ok
  have keep : Protects D (xorRead (bits k)) (names p) (boundary p k D) :=
    protects_iff.mpr (Subset.refl _)
  exact keep x hx b (fun i hi => (agree i hi).trans (eq i (projected_blocks hi)).symm)

theorem boundary_bound (hk : 0 < k) (width : Narrow k D) :
    (boundary p k D).card ≤ supportBound k (k+1) D.card :=
  projection_support hk (Nat.succ_pos k) width (Limits.apart k _)
    (fun _ _ => (Limits.row_card ..).le)
    (xor_free (fun _ _ => by simp [Limits.bits, Limits.row_card]))

theorem required (path : Pass p k D E d) (hj : j < p.h)
    (before : live p k D (testRow j)) (after : ¬live p k E (testRow j))
    (W : Finset Nat) (left : boundary p k D ⊆ W) (right : boundary p k E ⊆ W)
    (fresh : j ∉ W.image index) :
    (p.r - W.card) * p.b ≤ d := by
  obtain ⟨X, sub, price, rule⟩ := path
  let I := range p.r \ W.image index
  have size : p.r - W.card ≤ I.card := by
    have le := le_card_sdiff (W.image index) (range p.r)
    rw [card_range] at le
    exact (Nat.sub_le_sub_left card_image_le p.r).trans le
  have need : rectangle 0 I p.b ⊆ X := by
    intro v hv
    obtain ⟨i, hi, z, hz, rfl⟩ := mem_rectangle.mp hv
    obtain ⟨col, absent⟩ := mem_sdiff.mp hi
    have valid := mem_range.mp col
    have eq (u : Nat) (hu : u ∈ W) : route j i z u = testRow j u :=
      agrees (fun e => absent (mem_image.mpr ⟨u, hu, e⟩))
        (fun e => fresh (mem_image.mpr ⟨u, hu, e⟩))
    by_contra miss
    have start := change_labels before (fun u hu => eq u (left hu))
    have finish := rule _ start (false_target hj valid)
      (fun u hu => routed valid hz (sub hu) (fun e => miss (by rw [e] at hu; exact hu)))
    exact after (change_labels finish (fun u hu => (eq u (right hu)).symm))
  apply (Nat.mul_le_mul_right _ size).trans
  rw [← rect_card 0 I p.b]
  exact (card_le_card need).trans price

end B0009.Pebbling.Repeated.Cost

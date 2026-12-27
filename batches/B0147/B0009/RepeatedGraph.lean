module

public import B0009.PebbleWindow
public import Mathlib.Data.Nat.Pairing

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated
open Finset Resolution

structure Shape where
  r : Nat
  b : Nat
  h : Nat
  cols : 0 < r
  depth : 0 < b
  rows : 0 < h

def node (tag i j : Nat) := Nat.pair tag (Nat.pair i j)
abbrev low := node 0
abbrev high := node 1

def index (v : Nat) := v.unpair.2.unpair.1
def offset (v : Nat) := v.unpair.2.unpair.2

@[simp] theorem index_node (tag i j : Nat) : index (node tag i j) = i := by
  simp [index, node]

@[simp] theorem offset_node (tag i j : Nat) : offset (node tag i j) = j := by
  simp [offset, node]

def rectangle (tag : Nat) (I : Finset Nat) (n : Nat) : Finset Nat :=
  I.biUnion fun i => (range n).image (node tag i)

theorem mem_rectangle {tag n v : Nat} {I : Finset Nat} :
    v ∈ rectangle tag I n ↔ ∃ i ∈ I, ∃ j < n, node tag i j = v := by
  simp [rectangle]

theorem rect_card (tag : Nat) (I : Finset Nat) (n : Nat) :
    (rectangle tag I n).card = I.card * n := by
  have disj : (I : Set Nat).PairwiseDisjoint (fun i => (range n).image (node tag i)) := by
    intro i _ j _ ne
    refine disjoint_left.mpr ?_
    intro v hi hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    obtain ⟨y, _, eq⟩ := mem_image.mp hj
    exact ne (by simpa using congrArg index eq.symm)
  have size (i : Nat) : ((range n).image (node tag i)).card = n := by
    rw [card_image_of_injective, card_range]
    exact fun _ _ e => by simpa using congrArg offset e
  rw [rectangle, card_biUnion disj]
  simp [size]

namespace Shape

variable (p : Shape)

def vertices := rectangle 0 (range p.r) p.b ∪ rectangle 1 (range p.h) p.r
def last (j : Nat) := high j (p.r-1)
def anchor (i : Nat) := low i (p.b-1)
def marks := (range p.h).image p.last

theorem marks_card : p.marks.card = p.h := by
  rw [marks, card_image_of_injective, card_range]
  exact fun _ _ e => by simpa [last, high] using congrArg index e

theorem size : p.vertices.card = p.r*p.b + p.h*p.r := by
  rw [vertices, card_union_of_disjoint, rect_card, rect_card, card_range, card_range]
  refine disjoint_left.mpr ?_
  intro v ha hb
  obtain ⟨i, _, j, _, rfl⟩ := mem_rectangle.mp ha
  obtain ⟨x, _, y, _, e⟩ := mem_rectangle.mp hb
  simp [node, Nat.pair_eq_pair] at e

theorem mem_low {i j : Nat} (hi : i < p.r) (hj : j < p.b) : low i j ∈ p.vertices :=
  mem_union_left _ (mem_rectangle.mpr ⟨i, mem_range.mpr hi, j, hj, rfl⟩)

theorem mem_high {i j : Nat} (hj : j < p.h) (hi : i < p.r) : high j i ∈ p.vertices :=
  mem_union_right _ (mem_rectangle.mpr ⟨j, mem_range.mpr hj, i, hi, rfl⟩)

def prior (j i : Nat) : Finset Nat :=
  if i = 0 then if j = 0 then ∅ else {p.last (j-1)} else {high j (i-1)}

def parents (v : Nat) : Finset Nat :=
  let i := index v
  let j := offset v
  if v.unpair.1 = 0 then if j = 0 then ∅ else {low i (j-1)}
  else insert (p.anchor j) (p.prior i j)

theorem parents_low (i j : Nat) :
    p.parents (low i j) = if j = 0 then ∅ else {low i (j-1)} := by
  simp [parents, low, node, index, offset]

theorem parents_high (j i : Nat) :
    p.parents (high j i) = insert (p.anchor i) (p.prior j i) := by
  simp [parents, high, node, index, offset]

def rank (v : Nat) :=
  if v.unpair.1 = 0 then offset v else p.b + index v * p.r + offset v

theorem rank_low (i j : Nat) : p.rank (low i j) = j := by simp [rank, low, node, offset]

theorem rank_high (j i : Nat) : p.rank (high j i) = p.b + j * p.r + i := by
  simp [rank, high, node, index, offset]

theorem edges (v : Nat) (hv : v ∈ p.vertices) :
    (p.parents v).card ≤ 2 ∧ ∀ u ∈ p.parents v, u ∈ p.vertices ∧ p.rank u < p.rank v := by
  have cols := p.cols
  have depth := p.depth
  rcases mem_union.mp hv with leg | path
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_rectangle.mp leg
    rw [parents_low]
    split
    · simp
    · refine ⟨by simp, ?_⟩
      intro u hu
      obtain rfl := mem_singleton.mp hu
      exact ⟨p.mem_low (mem_range.mp hi) (by omega), by rw [rank_low, rank_low]; omega⟩
  · obtain ⟨j, hj, i, hi, rfl⟩ := mem_rectangle.mp path
    rw [parents_high]
    have row := mem_range.mp hj
    constructor
    · have h : (p.prior j i).card ≤ 1 := by unfold prior; split_ifs <;> simp
      exact (card_insert_le ..).trans (by omega)
    intro u hu
    rw [rank_high]
    rcases mem_insert.mp hu with rfl | old
    · exact ⟨p.mem_low hi (by omega), by rw [anchor, rank_low]; omega⟩
    · unfold prior at old
      split_ifs at old with h₁ h₂
      · contradiction
      · obtain rfl := mem_singleton.mp old
        refine ⟨p.mem_high (by omega) (by omega), ?_⟩
        rw [last, rank_high, Nat.sub_mul, one_mul]
        have := Nat.mul_le_mul_right p.r (show 1 ≤ j by omega)
        rw [one_mul] at this
        omega
      · obtain rfl := mem_singleton.mp old
        exact ⟨p.mem_high row (by omega), by rw [rank_high]; omega⟩

def graph : Graph where
  vertices := p.vertices
  target := p.last (p.h-1)
  parents := p.parents
  goal := p.mem_high (Nat.sub_lt p.rows (by decide)) (Nat.sub_lt p.cols (by decide))
  closed := fun v hv u hu => ((p.edges v hv).2 u hu).1
  loopless := fun v hv h => (Nat.lt_irrefl _) (((p.edges v hv).2 v h).2)

end Shape
end B0009.Pebbling.Repeated

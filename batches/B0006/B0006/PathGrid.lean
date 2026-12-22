module

public import B0006.Transition
public import Mathlib.Data.Nat.Pairing

@[expose] public section

namespace B0006
open Finset Statements

structure PathGrid where
  r : Nat
  b : Nat
  h : Nat
  r_pos : 0 < r
  b_pos : 0 < b
  h_pos : 0 < h

def node (tag i j : Nat) := Nat.pair tag (Nat.pair i j)
abbrev pathNode := node 0
abbrev crossNode := node 1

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

namespace PathGrid

variable (p : PathGrid)

def vertices := rectangle 0 (range p.r) p.b ∪ rectangle 1 (range p.h) p.r
def crossSink (j : Nat) := crossNode j (p.r-1)
def pathSink (i : Nat) := pathNode i (p.b-1)
def crossSinks := (range p.h).image p.crossSink

theorem card_crossSinks : p.crossSinks.card = p.h := by
  rw [crossSinks, card_image_of_injective, card_range]
  exact fun _ _ e => by simpa [crossSink, crossNode] using congrArg index e

theorem size : p.vertices.card = p.r*p.b + p.h*p.r := by
  rw [vertices, card_union_of_disjoint, rect_card, rect_card, card_range, card_range]
  refine disjoint_left.mpr ?_
  intro v ha hb
  obtain ⟨i, _, j, _, rfl⟩ := mem_rectangle.mp ha
  obtain ⟨x, _, y, _, e⟩ := mem_rectangle.mp hb
  simp [node, Nat.pair_eq_pair] at e

theorem mem_pathNode {i j : Nat} (hi : i < p.r) (hj : j < p.b) : pathNode i j ∈ p.vertices :=
  mem_union_left _ (mem_rectangle.mpr ⟨i, mem_range.mpr hi, j, hj, rfl⟩)

theorem mem_crossNode {i j : Nat} (hj : j < p.h) (hi : i < p.r) : crossNode j i ∈ p.vertices :=
  mem_union_right _ (mem_rectangle.mpr ⟨j, mem_range.mpr hj, i, hi, rfl⟩)

def crossPred (j i : Nat) : Finset Nat :=
  if i = 0 then if j = 0 then ∅ else {p.crossSink (j-1)} else {crossNode j (i-1)}

def parents (v : Nat) : Finset Nat :=
  let i := index v
  let j := offset v
  if v.unpair.1 = 0 then if j = 0 then ∅ else {pathNode i (j-1)}
  else insert (p.pathSink j) (p.crossPred i j)

theorem parents_pathNode (i j : Nat) :
    p.parents (pathNode i j) = if j = 0 then ∅ else {pathNode i (j-1)} := by
  simp [parents, pathNode, node, index, offset]

theorem parents_crossNode (j i : Nat) :
    p.parents (crossNode j i) = insert (p.pathSink i) (p.crossPred j i) := by
  simp [parents, crossNode, node, index, offset]

def rank (v : Nat) :=
  if v.unpair.1 = 0 then offset v else p.b + index v * p.r + offset v

theorem rank_pathNode (i j : Nat) : p.rank (pathNode i j) = j := by
  simp [rank, pathNode, node, offset]

theorem rank_crossNode (j i : Nat) : p.rank (crossNode j i) = p.b + j * p.r + i := by
  simp [rank, crossNode, node, index, offset]

theorem edges (v : Nat) (hv : v ∈ p.vertices) :
    (p.parents v).card ≤ 2 ∧ ∀ u ∈ p.parents v, u ∈ p.vertices ∧ p.rank u < p.rank v := by
  have cols := p.r_pos
  have depth := p.b_pos
  rcases mem_union.mp hv with vertical | horizontal
  · obtain ⟨i, hi, j, hj, rfl⟩ := mem_rectangle.mp vertical
    rw [parents_pathNode]
    split
    · simp
    · refine ⟨by simp, ?_⟩
      intro u hu
      obtain rfl := mem_singleton.mp hu
      exact ⟨p.mem_pathNode (mem_range.mp hi) (by omega),
        by rw [rank_pathNode, rank_pathNode]; omega⟩
  · obtain ⟨j, hj, i, hi, rfl⟩ := mem_rectangle.mp horizontal
    rw [parents_crossNode]
    have cross := mem_range.mp hj
    constructor
    · have h : (p.crossPred j i).card ≤ 1 := by unfold crossPred; split_ifs <;> simp
      exact (card_insert_le ..).trans (by omega)
    intro u hu
    rw [rank_crossNode]
    rcases mem_insert.mp hu with rfl | old
    · exact ⟨p.mem_pathNode hi (by omega), by rw [pathSink, rank_pathNode]; omega⟩
    · unfold crossPred at old
      split_ifs at old with h₁ h₂
      · contradiction
      · obtain rfl := mem_singleton.mp old
        refine ⟨p.mem_crossNode (by omega) (by omega), ?_⟩
        rw [crossSink, rank_crossNode, Nat.sub_mul, one_mul]
        have := Nat.mul_le_mul_right p.r (show 1 ≤ j by omega)
        rw [one_mul] at this
        omega
      · obtain rfl := mem_singleton.mp old
        exact ⟨p.mem_crossNode cross (by omega), by rw [rank_crossNode]; omega⟩

def graph : Graph where
  vertices := p.vertices
  target := p.crossSink (p.h-1)
  parents := p.parents
  target_mem := p.mem_crossNode (Nat.sub_lt p.h_pos (by decide)) (Nat.sub_lt p.r_pos (by decide))
  parents_subset := fun v hv u hu => ((p.edges v hv).2 u hu).1
  loopless := fun v hv h => (Nat.lt_irrefl _) (((p.edges v hv).2 v h).2)

end PathGrid

end B0006

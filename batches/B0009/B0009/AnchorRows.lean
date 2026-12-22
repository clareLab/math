module

public import B0009.Bands

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated.Batch
open Finset Resolution XorPebbling

variable {p : Shape} {k l j : Nat}

def anchorFacts (p : Shape) (r : Nat) := facts ((range r).image p.anchor)

theorem anchorFacts_card (p : Shape) (r : Nat) : (anchorFacts p r).card ≤ r :=
  card_image_le.trans (card_image_le.trans (card_range _).le)

theorem derive_anchors (p : Shape) (k : Nat) :
    Run p k (p.r+1) (anchorFacts p p.r) (p.r*p.b) := by
  have aux (i : Nat) (hi : i ≤ p.r) : Run p k (p.r+1) (anchorFacts p i) (i*p.b) := by
    induction i with
    | zero => simpa [anchorFacts, facts] using
        (Run.empty (p := p) (k := k) (m := p.r+1))
    | succ i ih =>
      have cap := (anchorFacts_card p i).trans (show i ≤ p.r by omega)
      have done := (ih (by omega)).anchor (Nat.succ_le_succ cap) hi
      simpa only [anchorFacts, facts, range_add_one, image_insert, Nat.succ_mul] using done
  exact aux _ le_rfl

theorem derive_row (hj : j < p.h)
    (h : Run p k (p.r+1) (incoming p j ∪ anchorFacts p p.r) l) :
    Run p k (p.r+1) (incoming p (j+1) ∪ anchorFacts p p.r) (l+p.r) := by
  have upto (i : Nat) (hi : i ≤ p.r) :
      Run p k (p.r+1) (facts (p.prior j i) ∪ anchorFacts p p.r) (l+i) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have cap : (facts (p.prior j i)).card ≤ 1 := card_image_le.trans (prior_card ..)
      have size := (card_union_le ..).trans (Nat.add_le_add cap (anchorFacts_card p p.r))
      have ready : facts (p.parents (high j i)) ⊆ facts (p.prior j i) ∪ anchorFacts p p.r := by
        rw [Shape.parents_high, facts, image_insert]
        refine insert_subset (mem_union_right _ ?_) subset_union_left
        exact mem_image_of_mem _ (mem_image_of_mem _ (mem_range.mpr hi))
      have step := (ih (by omega)).produce (size.trans (by omega)) (p.mem_high hj hi) ready
      have sub : facts (p.prior j (i+1)) ∪ anchorFacts p p.r ⊆
          insert (fact (high j i)) (facts (p.prior j i) ∪ anchorFacts p p.r) := by
        rw [show p.prior j (i+1) = {high j i} by simp [Shape.prior], facts,
          image_singleton, singleton_union]
        exact insert_subset (mem_insert_self ..) (subset_union_right.trans (subset_insert ..))
      exact step.erase sub
  have eq : p.prior j p.r = p.prior (j+1) 0 := by
    simp [Shape.prior, Shape.last, Nat.ne_of_gt p.cols]
  rw [incoming, ← eq]
  exact upto p.r le_rfl

theorem refute_with_anchors (p : Shape) (k : Nat) :
    ∃ d l, Refutes (problem p.graph k) 1 (capacity k (p.r+1)) Syntax d l ∧
      l ≤ (p.vertices.card + 1) * stepLength k := by
  have upto (j : Nat) (hj : j ≤ p.h) :
      Run p k (p.r+1) (incoming p j ∪ anchorFacts p p.r) (p.r*p.b+j*p.r) := by
    induction j with
    | zero => simpa [incoming, Shape.prior, facts] using derive_anchors p k
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact derive_row hj (ih (by omega))
  have final := (upto p.h le_rfl).erase (E := incoming p p.h) subset_union_left
  rw [Shape.size]
  exact final.finish ((incoming_card ..).trans (by omega))
    (by simp [incoming, Shape.prior, Nat.ne_of_gt p.rows, facts, Shape.graph])

end B0009.Pebbling.Repeated.Batch

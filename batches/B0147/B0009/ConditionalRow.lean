module

public import B0009.LocalBatch

@[expose] public section

open B0009.Statements

namespace B0009.Pebbling.Repeated
open Finset Resolution XorPebbling

namespace Batch

def fact (v : Nat) : Clause := {(v, true)}
def facts (V : Finset Nat) := V.image fact
def conditional (V : Finset Nat) (v : Nat) : Clause :=
  insert (v,true) (V.image fun u => (u,false))

variable {a : Assignment} {V : Finset Nat} {v i j k l m : Nat} {p : Shape} {D : BlockCNF}

@[simp] theorem fact_iff : Sat idSubst a (fact v) ↔ a v = true := by simp [Sat, fact, idSubst]

theorem conditional_iff :
    Sat idSubst a (conditional V v) ↔ ((∀ u ∈ V, a u = true) → a v = true) := by
  constructor
  · rintro ⟨x, hx, on⟩ yes
    rcases mem_insert.mp hx with rfl | mem
    · exact on
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp mem
      exact (Bool.false_ne_true (on.symm.trans (yes _ hu))).elim
  · intro h
    by_cases ok : ∀ u ∈ V, a u = true
    · exact ⟨_, mem_insert_self .., h ok⟩
    push Not at ok
    obtain ⟨u, hu, off⟩ := ok
    exact ⟨(u,false), mem_insert_of_mem (mem_image_of_mem _ hu), Bool.eq_false_iff.mpr off⟩

theorem fact_of_hits (sub : facts V ⊆ D) (yes : ∀ A ∈ D, Sat idSubst a A) :
    ∀ v ∈ V, a v = true :=
  fun _ hv => fact_iff.mp (yes _ (sub (mem_image_of_mem _ hv)))

theorem Run.produce (h : Run p k m D l) (fits : D.card ≤ m)
    (hv : v ∈ p.vertices) (ready : facts (p.parents v) ⊆ D) :
    Run p k m (insert (fact v) D) (l+1) := by
  have upto : (facts (p.parents v)).card ≤ 2 := card_image_le.trans (p.edges v hv).1
  let A := axiomAt p.graph v
  have ax : A ∈ formula p.graph := mem_insert_of_mem (mem_image_of_mem _ hv)
  refine h.step (P := insert A (facts (p.parents v))) fits
    ((card_insert_le ..).trans (by omega))
    (insert_subset (mem_union_right _ ax) (ready.trans subset_union_left)) (by simp [fact]) ?_
  intro a yes
  exact fact_iff.mpr (conditional_iff.mp (yes A (mem_insert_self ..))
    (fact_of_hits (subset_insert ..) yes))

theorem Run.chain (h : Run p k m D l) (fits : D.card + 1 ≤ m)
    (hi : i < p.r) (hj : j < p.b) :
    Run p k m (insert (fact (low i j)) D) (l + (j+1)) := by
  induction j with
  | zero =>
    exact h.produce (by omega) (p.mem_low hi hj) (by simp [Shape.parents_low, facts])
  | succ j ih =>
    have prev := ih (by omega)
    have step := prev.produce ((card_insert_le ..).trans fits) (p.mem_low hi hj)
      (by simp [Shape.parents_low, facts])
    rw [← Nat.add_assoc]
    exact step.erase
      (insert_subset (mem_insert_self ..) ((subset_insert ..).trans (subset_insert ..)))

theorem Run.anchor (h : Run p k m D l) (fits : D.card + 1 ≤ m)
    (hi : i < p.r) : Run p k m (insert (fact (p.anchor i)) D) (l + p.b) := by
  have done := h.chain fits hi (Nat.sub_lt p.depth (by decide : 0 < 1))
  rwa [Nat.sub_add_cancel p.depth] at done

theorem Run.finish (h : Run p k m D l) (fits : D.card ≤ m) (done : fact p.graph.target ∈ D) :
    ∃ d t, Refutes (problem p.graph k) 1 (capacity k m) Syntax d t ∧ t ≤ (l+1) * stepLength k := by
  let N : Clause := {(p.graph.target, false)}
  let P := insert (fact p.graph.target) ({N} : BlockCNF)
  have both : P ⊆ D ∪ formula p.graph :=
    insert_subset (mem_union_left _ done) (singleton_subset_iff.mpr
      (mem_union_right _ (mem_insert_self ..)))
  have count : P.card ≤ 3 := (card_insert_le ..).trans (by simp)
  have last := h.step (X := ∅) fits count both (by simp) (by
    intro a yes
    have on := fact_iff.mp (yes _ (mem_insert_self ..))
    have off : a p.graph.target = false := by
      simpa [N, Sat, idSubst] using yes N (mem_insert_of_mem (mem_singleton_self _))
    exact (Bool.false_ne_true (off.symm.trans on)).elim)
  exact last.close (mem_insert_self ..)

def incoming (p : Shape) (j : Nat) := facts (p.prior j 0)
def line (p : Shape) (j i : Nat) : BlockCNF :=
  if i = 0 then ∅ else {conditional (p.prior j 0) (high j (i-1))}

theorem prior_card (p : Shape) (j i : Nat) : (p.prior j i).card ≤ 1 := by
  unfold Shape.prior
  split_ifs <;> simp

theorem incoming_card (p : Shape) (j : Nat) : (incoming p j).card ≤ 1 :=
  card_image_le.trans (prior_card ..)

theorem line_card (p : Shape) (j i : Nat) : (line p j i).card ≤ 1 := by
  unfold line
  split <;> simp

theorem line_sound (yes : ∀ A ∈ line p j i, Sat idSubst a A)
    (input : ∀ u ∈ p.prior j 0, a u = true) :
    ∀ u ∈ p.prior j i, a u = true := by
  cases i with
  | zero => exact input
  | succ i =>
    have ok : conditional (p.prior j 0) (high j i) ∈ line p j (i+1) := by simp [line]
    simpa [Shape.prior] using conditional_iff.mp (yes _ ok) input

theorem Run.advance (h : Run p k m D l) (fits : D.card ≤ m) (hi : i < p.r) (hj : j < p.h)
    (tip : fact (p.anchor i) ∈ D) (old : line p j i ⊆ D) :
    Run p k m (line p j (i+1) ∪ D) (l+1) := by
  let A := axiomAt p.graph (high j i)
  have ax : A ∈ formula p.graph := mem_insert_of_mem (mem_image_of_mem _ (p.mem_high hj hi))
  let P := insert A (insert (fact (p.anchor i)) (line p j i))
  have sub : P ⊆ D ∪ formula p.graph :=
    insert_subset (mem_union_right _ ax) ((insert_subset tip old).trans subset_union_left)
  have size : P.card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ
    ((card_insert_le ..).trans (Nat.succ_le_succ (line_card ..))))
  have width : (conditional (p.prior j 0) (high j i)).card ≤ 3 :=
    (card_insert_le ..).trans ((Nat.succ_le_succ (card_image_le.trans
      (prior_card p j 0))).trans (by decide))
  simp only [line, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, singleton_union]
  refine h.step fits size sub width ?_
  intro a yes
  apply conditional_iff.mpr
  intro input
  have ready := line_sound (p := p) (j := j) (i := i)
    (fun U hu => yes U (mem_insert_of_mem (mem_insert_of_mem hu))) input
  apply conditional_iff.mp (yes _ (mem_insert_self ..))
  change ∀ u ∈ p.parents (high j i), a u = true
  rw [Shape.parents_high]
  intro u hu
  rcases mem_insert.mp hu with rfl | pre
  · exact fact_iff.mp (yes _ (mem_insert_of_mem (mem_insert_self ..)))
  · exact ready u pre

theorem Run.link (h : Run p k m D l) (fits : D.card ≤ m)
    (start : incoming p j ⊆ D) (row : line p j p.r ⊆ D) :
    Run p k m (incoming p (j+1) ∪ D) (l+1) := by
  have E : line p j p.r = {conditional (p.prior j 0) (p.last j)} := by
    simp [line, Nat.ne_of_gt p.cols, Shape.last]
  let P := line p j p.r ∪ incoming p j
  have size : P.card ≤ 3 :=
    (card_union_le ..).trans ((Nat.add_le_add (line_card ..) (incoming_card ..)).trans (by decide))
  have sub : P ⊆ D ∪ formula p.graph := (union_subset row start).trans subset_union_left
  have step := h.step (X := fact (p.last j)) fits size sub (by simp [fact]) (by
    intro a yes
    have cond := yes (conditional (p.prior j 0) (p.last j)) (mem_union_left _ (by simp [E]))
    exact fact_iff.mpr (conditional_iff.mp cond (fact_of_hits subset_union_right yes)))
  simpa [incoming, Shape.prior, facts] using step

end Batch
end B0009.Pebbling.Repeated

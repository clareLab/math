module

public import B0007.Statements.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace B0007
open Statements Finset

abbrev Clause := List Literal

def Holds (c : Clause) (a : Assignment) : Prop :=
  (c.any fun l => a l.1 == l.2) = true

def inner (V : Finset ℕ) (c : Clause) : Clause :=
  c.filter (fun l => decide (l.1 ∈ V))

def outer (V : Finset ℕ) (c : Clause) : Finset ℕ :=
  ((c.filter fun l => decide (l.1 ∉ V)).map Prod.fst).toFinset

def OuterFalsified (V : Finset ℕ) (a : Assignment) (c : Clause) : Prop :=
  ∀ l ∈ c, l.1 ∉ V → a l.1 ≠ l.2

def InnerUnsat (V : Finset ℕ) (K : Finset Clause) : Prop :=
  ∀ b : Assignment, ∃ c ∈ K, ¬ Holds (inner V c) b

structure MinimalCore (f : CNF) (V : Finset ℕ) (a : Assignment) (K : Finset Clause) : Prop where
  subset : ∀ c ∈ K, c ∈ f
  outer_falsified : ∀ c ∈ K, OuterFalsified V a c
  inner_unsat : InnerUnsat V K
  minimal : ∀ c ∈ K, ∃ b : Assignment, ∀ e ∈ K, e ≠ c → Holds (inner V e) b

def outerVars (V : Finset ℕ) (K : Finset Clause) : Finset ℕ :=
  K.biUnion (outer V)

variable {f : CNF} {V : Finset ℕ} {a b : Assignment} {K : Finset Clause} {c : Clause}

@[simp] theorem mem_inner {l : Literal} :
    l ∈ inner V c ↔ l ∈ c ∧ l.1 ∈ V := by simp [inner]

@[simp] theorem mem_outer {i : ℕ} :
    i ∈ outer V c ↔ ∃ l ∈ c, l.1 ∉ V ∧ l.1 = i := by
  simp [outer, and_assoc]

theorem exists_minimalCore (bad : ¬ Completes f V a) : ∃ K, MinimalCore f V a K := by
  classical
  let A := f.toFinset.filter (OuterFalsified V a)
  have no : InnerUnsat V A := by
    intro b
    by_contra miss
    apply bad
    refine ⟨fun i => if i ∈ V then b i else a i, fun i h => by simp [h], ?_⟩
    apply List.all_eq_true.mpr
    intro c hc
    apply List.any_eq_true.mpr
    by_cases active : OuterFalsified V a c
    · have h : Holds (inner V c) b :=
        by_contradiction fun fail => miss ⟨c, by simp [A,hc,active], fail⟩
      obtain ⟨l, hl, ok⟩ := List.any_eq_true.mp h
      obtain ⟨mem, inside⟩ := mem_inner.mp hl
      exact ⟨l, mem, by simpa only [inside, ↓reduceIte] using ok⟩
    · unfold OuterFalsified at active
      push Not at active
      obtain ⟨l, hl, outside, ok⟩ := active
      exact ⟨l, hl, by simp [outside, ok]⟩
  let family := A.powerset.filter (InnerUnsat V)
  obtain ⟨M, hM, minimal⟩ := exists_min_image family Finset.card ⟨A, by simp [family,no]⟩
  obtain ⟨hsub, unsat⟩ := mem_filter.mp hM
  have kept (c) (hc : c ∈ M) := mem_filter.mp (mem_powerset.mp hsub hc)
  refine ⟨M, fun c hc => List.mem_toFinset.mp (kept c hc).1, fun c hc =>
    (kept c hc).2, unsat, ?_⟩
  intro c hc
  by_contra miss
  have no' : InnerUnsat V (M.erase c) := by
    intro b
    by_contra h
    exact miss ⟨b, fun e he ne => by_contradiction fun bad' =>
      h ⟨e, mem_erase.mpr ⟨ne, he⟩, bad'⟩⟩
  exact (card_erase_lt_of_mem hc).not_ge (minimal _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hsub)),no'⟩))

variable (h : MinimalCore f V a K)
include h

theorem MinimalCore.exists_critical_assignment (hc : c ∈ K) :
    ∃ b, ¬ Holds (inner V c) b ∧ ∀ e ∈ K, e ≠ c → Holds (inner V e) b := by
  obtain ⟨b, ok⟩ := h.minimal c hc
  obtain ⟨e, he, miss⟩ := h.inner_unsat b
  have eq : e = c := by_contradiction fun ne => miss (ok e he ne)
  exact ⟨b, eq ▸ miss, ok⟩

theorem MinimalCore.outerVars_spec {i} (hi : i ∈ outerVars V K) :
    i ∉ V ∧ ∃ c ∈ f, ∃ l ∈ c, l.1 = i := by
  obtain ⟨c, hc, hi⟩ := mem_biUnion.mp hi
  obtain ⟨l, hl, out, rfl⟩ := mem_outer.mp hi
  exact ⟨out, c, h.subset c hc, l, hl, rfl⟩

theorem MinimalCore.not_completes (same : ∀ i ∈ outerVars V K, b i = a i) : ¬ Completes f V b := by
  rintro ⟨u, agrees, ok⟩
  obtain ⟨c, hc, miss⟩ := h.inner_unsat u
  obtain ⟨l, hl, yes⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok c (h.subset c hc))
  by_cases inside : l.1 ∈ V
  · exact miss (List.any_eq_true.mpr ⟨l, mem_inner.mpr ⟨hl, inside⟩, yes⟩)
  have pin : l.1 ∈ outerVars V K := mem_biUnion.mpr ⟨c, hc, mem_outer.mpr ⟨l, hl, inside, rfl⟩⟩
  refine h.outer_falsified c hc l hl inside ((same _ pin).symm.trans ?_)
  rw [agrees _ inside]
  exact beq_iff_eq.mp yes

end B0007

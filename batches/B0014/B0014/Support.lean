module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0014.Support

open Finset

variable {ι Ω : Type} [DecidableEq ι] [DecidableEq Ω]
variable (G : ι → Finset Ω)

def touches (J : Finset ι) (x : Ω) : Prop := ∃ i ∈ J, x ∈ G i

def uniqueAt (J : Finset ι) (x : Ω) : Prop :=
  ∃ i ∈ J, x ∈ G i ∧ ∀ j ∈ J, x ∈ G j → j = i

def enclosed (J : Finset ι) (S : Finset Ω) : Prop := ∀ x, uniqueAt G J x → x ∈ S

omit [DecidableEq ι] [DecidableEq Ω] in
theorem persists {J K : Finset ι} {x : Ω} (sub : J ⊆ K) (u : uniqueAt G K x)
    (t : touches G J x) : uniqueAt G J x := by
  obtain ⟨i, hi, hx, only⟩ := u
  obtain ⟨j, hj, hj'⟩ := t
  have e := only j (sub hj) hj'
  subst j
  exact ⟨i, hj, hx, fun a ha => only a (sub ha)⟩

omit [DecidableEq Ω] in
theorem union_closed {J K : Finset ι} {S : Finset Ω}
    (j : enclosed G J S) (k : enclosed G K S) : enclosed G (J ∪ K) S := by
  intro x u
  obtain ⟨a, ha, hx, honly⟩ := u
  have h : uniqueAt G (J ∪ K) x := ⟨a, ha, hx, honly⟩
  rcases mem_union.mp ha with yes|yes
  · exact j x (persists G (subset_union_left) h ⟨a, yes, hx⟩)
  · exact k x (persists G (subset_union_right) h ⟨a, yes, hx⟩)

omit [DecidableEq Ω] in
theorem absorb {J K : Finset ι} {T : Finset Ω}
    (hJ : enclosed G J T)
    (hK : ∀ x, uniqueAt G K x → x ∈ T ∨ touches G J x) :
    enclosed G (J ∪ K) T := by
  intro x h
  by_cases hj : touches G J x
  · exact hJ x (persists G subset_union_left h hj)
  · have hk : touches G K x := by
      obtain ⟨a, ha, hx, _⟩ := h
      rcases mem_union.mp ha with e|e
      · exact (hj ⟨a, e, hx⟩).elim
      · exact ⟨a, e, hx⟩
    exact (hK x (persists G subset_union_right h hk)).resolve_right hj

omit [DecidableEq ι] [DecidableEq Ω] in
theorem fresh_leaf {J K : Finset ι} {T : Finset Ω} (sub : J ⊆ K)
    (hJ : enclosed G J T) (hK : ¬ enclosed G K T) :
    ∃ x, uniqueAt G K x ∧ x ∉ T ∧ ¬ touches G J x := by
  unfold enclosed at hK
  push Not at hK
  obtain ⟨x, u, hx⟩ := hK
  exact ⟨x, u, hx, fun t => hx (hJ x (persists G sub u t))⟩

end B0014.Support

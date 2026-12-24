module

public import B0009.ResolutionCurve

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

inductive WeightedTrace (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop)
    (weight : Family → Nat) : Family → Nat → Nat → Nat → Prop
  | start : WeightedTrace Q k s rule weight ∅ 0 0 0
  | next {D E d l z a b} (prev : WeightedTrace Q k s rule weight D d l z)
      (act : Move (Q.image asDNF) rule D E a b) (ok : Within k s E) :
      WeightedTrace Q k s rule weight E (d+a) (l+b) (z+a*weight D)

def WeightedRefutes (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop)
    (weight : Family → Nat) (d l z : Nat) : Prop :=
  ∃ D, WeightedTrace Q k s rule weight D d l z ∧ ∅ ∈ D

variable {Q : BlockCNF} {k s d l z : Nat} {D : Family} {weight : Family → Nat}
    {rule : Family → Formula → Prop}

theorem WeightedTrace.source (h : WeightedTrace Q k s rule weight D d l z) :
    Source Q k s rule ∅ D d l := by
  induction h with
  | start => exact .idle (by simp [Within])
  | next _ step ok ih => exact ih.next step ok

theorem WeightedRefutes.refutes (h : WeightedRefutes Q k s rule weight d l z) :
    Refutes Q k s rule d l := by
  obtain ⟨D, run, stop⟩ := h
  exact ⟨D, run.source, stop⟩

theorem WeightedTrace.bound {c : Nat} (h : WeightedTrace Q k s rule weight D d l z)
    (hle : ∀ F, Within k s F → weight F ≤ c) : z ≤ d*c := by
  induction h with
  | start => simp
  | @next D _ _ _ _ a _ prev _ _ ih =>
    rw [Nat.add_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (hle _ prev.source.last))

theorem WeightedRefutes.bound {c : Nat} (h : WeightedRefutes Q k s rule weight d l z)
    (hle : ∀ F, Within k s F → weight F ≤ c) : z ≤ d*c := by
  obtain ⟨_, run, _⟩ := h
  exact run.bound hle

end B0009.Resolution

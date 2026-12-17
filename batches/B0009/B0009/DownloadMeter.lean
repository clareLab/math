module

public import B0009.ResolutionCurve

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

inductive Meter (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop)
    (fee : Family → Nat) : Family → Nat → Nat → Nat → Prop
  | start : Meter Q k s rule fee ∅ 0 0 0
  | next {D E d l z a b} (prev : Meter Q k s rule fee D d l z)
      (act : Move (Q.image asDNF) rule D E a b) (ok : Within k s E) :
      Meter Q k s rule fee E (d+a) (l+b) (z+a*fee D)

def Billed (Q : BlockCNF) (k s : Nat) (rule : Family → Formula → Prop)
    (fee : Family → Nat) (d l z : Nat) : Prop :=
  ∃ D, Meter Q k s rule fee D d l z ∧ ∅ ∈ D

variable {Q : BlockCNF} {k s d l z : Nat} {D : Family} {fee : Family → Nat}
    {rule : Family → Formula → Prop}

theorem Meter.source (h : Meter Q k s rule fee D d l z) : Source Q k s rule ∅ D d l := by
  induction h with
  | start => exact .idle (by simp [Within])
  | next _ step ok ih => exact ih.next step ok

theorem Billed.refutes (h : Billed Q k s rule fee d l z) : Refutes Q k s rule d l := by
  obtain ⟨D, run, stop⟩ := h
  exact ⟨D, run.source, stop⟩

theorem Meter.bound {c : Nat} (h : Meter Q k s rule fee D d l z)
    (hle : ∀ F, Within k s F → fee F ≤ c) : z ≤ d*c := by
  induction h with
  | start => simp
  | @next D _ _ _ _ a _ prev _ _ ih =>
    rw [Nat.add_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (hle _ prev.source.last))

theorem Billed.bound {c : Nat} (h : Billed Q k s rule fee d l z)
    (hle : ∀ F, Within k s F → fee F ≤ c) : z ≤ d*c := by
  obtain ⟨_, run, _⟩ := h
  exact run.bound hle

end B0009.Resolution

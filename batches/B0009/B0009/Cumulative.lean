module

public import B0009.WeightedLower

@[expose] public section

open B0009.Statements

namespace B0009.Resolution
open Finset

variable {Q : BlockCNF} {k s d l z : Nat} {D : Family} {rule : Family → Formula → Prop}

theorem _root_.B0009.Statements.Volume.weighted (h : Volume Q k s rule D d l z)
    (weight : Family → Nat) (le : ∀ F, weight F ≤ F.card) :
    ∃ x, WeightedTrace Q k s rule weight D d l x ∧ x ≤ z := by
  induction h with
  | start => exact ⟨0, .start, le_rfl⟩
  | @next D _ _ _ _ _ _ _ act ok ih =>
    obtain ⟨x, run, bound⟩ := ih
    refine ⟨_, run.next act ok, Nat.add_le_add bound ?_⟩
    cases act with
    | load src =>
      rw [one_mul]
      exact (le D).trans (card_le_card (subset_insert ..))
    | infer | drop => simp

theorem _root_.B0009.Statements.Cumulative.weighted (h : Cumulative Q k s rule d l z)
    (weight : Family → Nat) (le : ∀ F, weight F ≤ F.card) :
    ∃ x, WeightedRefutes Q k s rule weight d l x ∧ x ≤ z := by
  obtain ⟨D, run, done⟩ := h
  obtain ⟨x, hrun, bound⟩ := run.weighted weight le
  exact ⟨x, ⟨D, hrun, done⟩, bound⟩

theorem _root_.B0009.Statements.Cumulative.refutes (h : Cumulative Q k s rule d l z) :
    Refutes Q k s rule d l :=
  (h.weighted card (fun _ => le_rfl)).choose_spec.1.refutes

theorem _root_.B0009.Statements.Refutes.cumulative (h : Refutes Q k s rule d l) :
    ∃ z, Cumulative Q k s rule d l z := by
  obtain ⟨D, path, done⟩ := h
  suffices ∃ z, Volume Q k s rule D d l z by
    obtain ⟨z, run⟩ := this
    exact ⟨z, D, run, done⟩
  clear done
  induction path with
  | idle => exact ⟨0, .start⟩
  | next _ act ok ih =>
    obtain ⟨_, prev⟩ := ih
    exact ⟨_, prev.next act ok⟩

theorem _root_.B0009.Statements.Volume.bound (h : Volume Q k s rule D d l z) :
    z + s*D.card ≤ 2*(s*l) := by
  induction h with
  | start => simp
  | @next D E d l z a b _ act ok ih =>
    have cap := ok.1
    have hstep (inc : E.card ≤ D.card+1) : z+E.card+s*E.card ≤ 2*(s*(l+1)) := by
      have step := Nat.mul_le_mul_left s inc
      rw [Nat.mul_succ] at step ⊢
      omega
    cases act with
    | load => exact hstep (card_insert_le ..)
    | infer => exact hstep (card_insert_le ..)
    | @drop A present =>
      have diff : (D.erase A).card+1 = D.card := card_erase_add_one present
      rw [← diff, Nat.mul_succ] at ih
      rw [Nat.add_zero]
      omega

theorem _root_.B0009.Statements.Cumulative.bound (h : Cumulative Q k s rule d l z) :
    z ≤ 2*(s*l) := by
  obtain ⟨_, path, _⟩ := h
  exact (Nat.le_add_right ..).trans path.bound

end B0009.Resolution

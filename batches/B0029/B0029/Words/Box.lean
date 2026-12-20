module

public import B0029.Words.Automaton
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029.Words
open Finset

def Step (M : Automaton) (d limit q : ℕ) (s : Tag) :=
  M.go q s = 0 ∨
    M.go q s < limit ∧
    M.forced q ≤ M.forced (M.go q s) + (if s = .yes then 1 else 0) ∧
    M.potential q + 1 ≤ M.potential (M.go q s) + (if s = .no then 0 else d + 1)

def Safe (M : Automaton) (d limit offset q : ℕ) :=
  (M.final q = true → M.forced q = 0 ∧ M.potential q ≤ offset) ∧
    Step M d limit q .no ∧ Step M d limit q .yes ∧ Step M d limit q .free

structure Correct (M : Automaton) (d limit offset : ℕ) : Prop where
  start : 1 < limit
  floor : d ≤ M.forced 1
  head : d * (d - 1) + offset ≤ M.potential 1
  safe : ∀ q < limit, Safe M d limit offset q

structure Sound (M : Automaton) (d offset q n : ℕ) (X : Face) (p : Cell) : Prop where
  accepts : p.1 ⊆ X ∧ ∀ i ∈ X, i < n → i ∈ p.2
  inside : p.2 ⊆ range n
  nested : p.1 ⊆ p.2
  floor : M.forced q ≤ p.1.card
  potential : M.potential q + n ≤ (d + 1) * p.2.card + offset
  closed : ∀ Y : Face, p.1 ⊆ Y → (∀ i ∈ Y, i < n → i ∈ p.2) → p ∈ paths M q n Y

variable {M : Automaton} {d limit offset q n : ℕ} {X : Face} {p : Cell}

private theorem advance_path (s : Tag) (r : M.go q s ≠ 0)
    (choice : s = literal (decide (n ∈ X)) ∨ s = .free)
    (valid : Step M d limit q s)
    (tail : Sound M d offset (M.go q s) n X p) :
    Sound M d offset q (n + 1) X (push n s p) := by
  obtain ⟨_, f, g⟩ := valid.resolve_left r
  have outside : n ∉ p.2 := fun h => (mem_range.mp (tail.inside h)).false
  have absent : n ∉ p.1 := fun h => outside (tail.nested h)
  have both := tail.accepts
  have new (Y : Face) (l : (push n s p).1 ⊆ Y)
      (u : ∀ i ∈ Y, i < n + 1 → i ∈ (push n s p).2) :
      p ∈ paths M (M.go q s) n Y := by
    refine tail.closed Y (Subset.trans ?_ l) (fun i hi lt => ?_)
    · cases s <;> simp [push]
    have w := u i hi (by omega)
    cases s <;> simp only [push, mem_insert] at w <;> exact
      (by first | exact w | exact w.resolve_left lt.ne)
  constructor
  · have yes : s = .yes → n ∈ X := by
      intro h
      by_contra miss
      simp [h, miss, literal] at choice
    have no : s = .no → n ∉ X := by
      intro h hit
      simp [h, hit, literal] at choice
    constructor
    · cases s with
      | yes => exact insert_subset (yes rfl) both.1
      | _ => exact both.1
    intro i hi le
    rcases (show i < n ∨ i = n by omega) with lt|rfl
    · have h := both.2 i hi lt
      cases s <;> simp [push, h]
    cases s with
    | no => exact (no rfl hi).elim
    | _ => simp [push]
  · have base := tail.inside.trans (range_mono (Nat.le_succ n))
    cases s with
    | no => exact base
    | _ => exact insert_subset (mem_range.mpr (Nat.lt_succ_self _)) base
  · have := tail.nested
    cases s with
    | no => exact this
    | yes => exact insert_subset_insert _ this
    | free => exact this.trans (subset_insert ..)
  · have := tail.floor
    cases s <;> simp only [push, card_insert_of_notMem absent] <;> simp at f <;> omega
  · have := tail.potential
    cases s <;> simp only [push, card_insert_of_notMem outside] <;>
      simp at g <;> first | omega | (rw [Nat.mul_succ]; omega)
  · intro Y l u
    have h := new Y l u
    rw [paths, List.mem_append]
    by_cases b : s = .free
    · subst s; exact .inr (by simp only [ite_eq_right r]; exact List.mem_map_of_mem h)
    have eq : literal (decide (n ∈ Y)) = s := by
      cases s with
      | free => contradiction
      | no =>
        have hz : n ∉ Y := fun hit => outside (u n hit (Nat.lt_succ_self _))
        simp [literal, hz]
      | yes =>
        have hz : n ∈ Y := l (by simp [push])
        simp [literal, hz]
    left
    simp only [eq, ite_eq_right r]
    exact List.mem_map_of_mem h

theorem sound (h : Correct M d limit offset) (small : q < limit)
    (run : p ∈ paths M q n X) : Sound M d offset q n X p := by
  induction n generalizing q p with
  | zero =>
    rw [paths] at run
    split at run
    · rename_i yes
      have need := (h.safe q small).1 (by simp only [Bool.and_eq_true] at yes; exact yes.2)
      obtain rfl := List.mem_singleton.mp run
      refine ⟨by simp, by simp, by simp, by simpa using need.1, by simpa using need.2, ?_⟩
      intro Y _ _
      simp only [paths, ite_eq_left yes, List.mem_singleton]
    simp at run
  | succ n ih =>
    have step (s : Tag) : Step M d limit q s := by
      obtain ⟨_, a, b, c⟩ := h.safe q small
      cases s <;> assumption
    rw [paths] at run
    rcases List.mem_append.mp run with a|a <;> dsimp only at a <;> split at a <;> try contradiction
    all_goals
      rename_i nz
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp a
      exact advance_path _ nz (by first | exact .inl rfl | exact .inr rfl)
        (step _) (ih ((step _).resolve_left nz).1 hp)

end B0029.Words

module

public import B0029.Words.Sound
import Mathlib.Tactic.Linarith

@[expose] public section

namespace B0029.Words
open Finset

structure SubsetDFA where
  states : ℕ → List ℕ
  ones : ℕ → ℕ
  delta : ℕ → Bool → ℕ

def StepValid (M : Automaton) (D : SubsetDFA) (d limit i : ℕ) (b : Bool) :=
  D.delta i b < limit ∧
  D.ones (D.delta i b) = min d (D.ones i + b.toNat) ∧
  (advance M b (D.states i)).isPerm (D.states (D.delta i b)) = true

def Consistent (M : Automaton) (D : SubsetDFA) (d limit i : ℕ) :=
  weight M (D.states i) = (if d ≤ D.ones i then 1 else 0) ∧
  StepValid M D d limit i false ∧ StepValid M D d limit i true

structure UniqueRuns (M : Automaton) (D : SubsetDFA) (d limit : ℕ) : Prop where
  start : 0 < limit
  initial : D.states 0 = [1]
  zero : D.ones 0 = 0
  consistent : ∀ i < limit, Consistent M D d limit i

variable {M : Automaton} {D : SubsetDFA} {d limit offset bound n i : ℕ}

theorem UniqueRuns.count_eq (h : UniqueRuns M D d bound) (X : Finset ℕ) (valid : i < bound) :
    count M n X (D.states i) = if d ≤ D.ones i + pre X n then 1 else 0 := by
  induction n generalizing i with
  | zero =>
    rw [count_zero, (h.consistent i valid).1]
    simp [pre]
  | succ n ih =>
    let b := decide (n ∈ X)
    have hstep : StepValid M D d bound i b := by
      obtain ⟨_, u, v⟩ := h.consistent i valid
      cases b <;> assumption
    obtain ⟨small, seen, move⟩ := hstep
    rw [count_succ, count_perm M n X (List.isPerm_iff.mp move), ih small, seen, pre_step]
    have eq : b.toNat = if n ∈ X then 1 else 0 := by simp [b, Bool.toNat]
    rw [← eq]
    split <;> split <;> first | rfl | omega

theorem UniqueRuns.unique (h : UniqueRuns M D d bound) (X : Finset ℕ) (sub : X ⊆ range n)
    (big : d ≤ X.card) : ∃ p, paths M 1 n X = [p] := by
  have one := h.count_eq (n := n) X h.start
  have eq : pre X n = X.card := congrArg Finset.card (filter_true_of_mem
    (fun _ hx => mem_range.mp (sub hx)))
  rw [h.initial, h.zero, eq, Nat.zero_add, ite_eq_left big] at one
  exact List.length_eq_one_iff.mp (by simpa [count] using one)

theorem hasPartition_of_unique (good : Correct M d limit offset)
    (unique : ∀ X ⊆ range n, d ≤ X.card → ∃ p, paths M 1 n X = [p])
    (pos : 0 < d) (le : d ≤ n) : HasPartition n d (optimalQ n d) := by
  classical
  let P := (range n).powerset.biUnion (fun X => (paths M 1 n X).toFinset)
  refine ⟨P, ?_, ?_⟩
  · intro p hp
    obtain ⟨X, _, hit⟩ := mem_biUnion.mp hp
    have result := sound good good.start (List.mem_toFinset.mp hit)
    refine ⟨good.lower_init.trans result.lower_le, result.nested, result.inside, ?_⟩
    have high := good.upper_init
    have cap := result.upper_le
    have div := Nat.div_mul_le_self (n - d) (d + 1)
    unfold optimalQ
    have m : (d + 1) * d + (n - d) = d * (d - 1) + n + d := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.add_mul, Nat.one_mul]
      have := Nat.le_mul_of_pos_right d pos
      omega
    by_contra! less
    have squeeze := Nat.mul_le_mul_left (d + 1)
      (show p.2.card + 1 ≤ d + (n - d) / (d + 1) from less)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_comm (d + 1) ((n - d) / (d + 1))] at squeeze
    omega
  intro X inside enough
  obtain ⟨p, only⟩ := unique X inside enough
  have hit : p ∈ paths M 1 n X := by simp [only]
  have ok := sound good good.start hit
  refine ⟨p, ⟨mem_biUnion.mpr ⟨X, mem_powerset.mpr inside, List.mem_toFinset.mpr hit⟩,
    ok.accepts.1, fun j hj => ok.accepts.2 j hj (mem_range.mp (inside hj))⟩, ?_⟩
  rintro q ⟨hq, lo, hi⟩
  obtain ⟨Y, _, mem⟩ := mem_biUnion.mp hq
  have cover := (sound good good.start (List.mem_toFinset.mp mem)).closed X lo
    (fun _ hx _ => hi hx)
  rwa [only, List.mem_singleton] at cover

theorem hasPartition_of_certs (good : Correct M d limit offset) (runs : UniqueRuns M D d bound)
    (pos : 0 < d) (le : d ≤ n) : HasPartition n d (optimalQ n d) :=
  hasPartition_of_unique good runs.unique pos le

end B0029.Words

module

public import B0029.Words.Table

@[expose] public section

namespace B0029.Words
open Finset

def ConsistentMod (M : Automaton) (D : SubsetDFA) (time : ℕ → ℕ) (d limit i : ℕ) :=
  (d ≤ D.ones i → time i % (d + 1) = d → weight M (D.states i) = 1) ∧
  StepValid M D d limit i false ∧ StepValid M D d limit i true ∧
  time (D.delta i false) = (time i + 1) % (d + 1) ∧
  time (D.delta i true) = (time i + 1) % (d + 1)

instance (M : Automaton) (D : SubsetDFA) (time : ℕ → ℕ) (d limit i : ℕ) :
    Decidable (ConsistentMod M D time d limit i) := by
  unfold ConsistentMod
  infer_instance

structure Periodic (M : Automaton) (D : SubsetDFA) (time : ℕ → ℕ) (d limit : ℕ) : Prop where
  start : 0 < limit
  initial : D.states 0 = [1]
  zero : D.ones 0 = 0
  first : time 0 = 0
  consistent : ∀ i < limit, ConsistentMod M D time d limit i

variable {M : Automaton} {D : SubsetDFA} {time : ℕ → ℕ} {d limit offset bound n i : ℕ}

theorem Periodic.count_eq (h : Periodic M D time d bound) (X : Finset ℕ) (valid : i < bound)
    (residue : (time i + n) % (d + 1) = d) (enough : d ≤ D.ones i + pre X n) :
    count M n X (D.states i) = 1 := by
  induction n generalizing i with
  | zero =>
    rw [count_zero]
    simp [pre] at enough
    exact (h.consistent i valid).1 enough (by simpa using residue)
  | succ n ih =>
    let b := decide (n ∈ X)
    have hstep : StepValid M D d bound i b ∧ time (D.delta i b) = (time i + 1) % (d + 1) := by
      obtain ⟨_, u, v, g, f⟩ := h.consistent i valid
      cases b <;> constructor <;> assumption
    obtain ⟨⟨small, seen, move⟩, tick⟩ := hstep
    rw [count_succ, count_perm M n X (List.isPerm_iff.mp move)]
    refine ih small ?_ ?_
    · rw [tick, Nat.mod_add_mod, show time i + 1 + n = time i + (n + 1) by omega]
      exact residue
    rw [pre_step] at enough
    have eq : b.toNat = if n ∈ X then 1 else 0 := by simp [b, Bool.toNat]
    rw [seen, eq]
    omega

theorem hasPartition_of_periodic (good : Correct M d limit offset)
    (runs : Periodic M D time d bound)
    (pos : 0 < d) (le : d ≤ n) (residue : n % (d + 1) = d) :
    HasPartition n d (optimalQ n d) := by
  apply hasPartition_of_unique good _ pos le
  intro X sub big
  have eq : pre X n = X.card := congrArg Finset.card (filter_true_of_mem
    (fun _ hx => mem_range.mp (sub hx)))
  have one := runs.count_eq (n := n) X runs.start
    (by rwa [runs.first, Nat.zero_add]) (by rwa [runs.zero, eq, Nat.zero_add])
  rw [runs.initial] at one
  exact List.length_eq_one_iff.mp (by simpa [count] using one)

end B0029.Words

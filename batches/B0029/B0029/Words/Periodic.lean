module

public import B0029.Words.Table

@[expose] public section

namespace B0029.Words
open Finset

def AtPhase (M : Automaton) (D : Tracker) (time : ℕ → ℕ) (d limit i : ℕ) :=
  (d ≤ D.seen i → time i % (d + 1) = d → weight M (D.live i) = 1) ∧
  Tracks M D d limit i false ∧ Tracks M D d limit i true ∧
  time (D.next i false) = (time i + 1) % (d + 1) ∧
  time (D.next i true) = (time i + 1) % (d + 1)

instance (M : Automaton) (D : Tracker) (time : ℕ → ℕ) (d limit i : ℕ) :
    Decidable (AtPhase M D time d limit i) := by
  unfold AtPhase
  infer_instance

structure Periodic (M : Automaton) (D : Tracker) (time : ℕ → ℕ) (d limit : ℕ) : Prop where
  start : 0 < limit
  initial : D.live 0 = [1]
  zero : D.seen 0 = 0
  first : time 0 = 0
  consistent : ∀ i < limit, AtPhase M D time d limit i

variable {M : Automaton} {D : Tracker} {time : ℕ → ℕ} {d limit offset bound n i : ℕ}

theorem Periodic.counted (h : Periodic M D time d bound) (X : Face) (valid : i < bound)
    (phase : (time i + n) % (d + 1) = d) (enough : d ≤ D.seen i + pre X n) :
    count M n X (D.live i) = 1 := by
  induction n generalizing i with
  | zero =>
    rw [count_zero]
    simp [pre] at enough
    exact (h.consistent i valid).1 enough (by simpa using phase)
  | succ n ih =>
    let b := decide (n ∈ X)
    have live : Tracks M D d bound i b ∧ time (D.next i b) = (time i + 1) % (d + 1) := by
      obtain ⟨_, u, v, g, f⟩ := h.consistent i valid
      cases b <;> constructor <;> assumption
    obtain ⟨⟨small, seen, move⟩, tick⟩ := live
    rw [count_succ, count_perm M n X (List.isPerm_iff.mp move)]
    refine ih small ?_ ?_
    · rw [tick, Nat.mod_add_mod, show time i + 1 + n = time i + (n + 1) by omega]
      exact phase
    rw [pre_step] at enough
    have eq : b.toNat = if n ∈ X then 1 else 0 := by simp [b, Bool.toNat]
    rw [seen, eq]
    omega

theorem periodic (good : Correct M d limit offset) (full : Periodic M D time d bound)
    (pos : 0 < d) (le : d ≤ n) (phase : n % (d + 1) = d) :
    Reaches n d (target n d) := by
  apply of_unique good _ pos le
  intro X sub big
  have eq : pre X n = X.card := congrArg Finset.card (filter_true_of_mem
    (fun _ hx => mem_range.mp (sub hx)))
  have one := full.counted (n := n) X full.start
    (by rwa [full.first, Nat.zero_add]) (by rwa [full.zero, eq, Nat.zero_add])
  rw [full.initial] at one
  exact List.length_eq_one_iff.mp (by simpa [count] using one)

end B0029.Words

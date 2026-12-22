module

public import B0023.Statements.Basic

@[expose] public section

namespace B0025.Statements
open B0023.Statements

def cut {M N : ℕ} (j : Fin M) (t : ℕ) (x : Fin M → Fin N) : Bool := decide (t ≤ (x j : ℕ))

def Thresholds (M N : ℕ) : Type := {f : (Fin M → Fin N) → Bool // ∃ j t, t ≤ N ∧ f = cut j t}

def fits {M N : ℕ} (z : (Fin M → Fin N) × Bool) (h : Thresholds M N) : Prop := h.1 z.1 = z.2

def HasScheme (M N k : ℕ) : Prop := Nonempty (Compression Unit (fits (M := M) (N := N)) k)

/-- R0065 Proper stable compression of one-sided thresholds on single coordinates of the grid [N]^M
  needs exactly M examples when N = 3, or when M is odd and N ≥ 3: for natural numbers M ≥ 1, N and
  k, take the class of functions x ↦ [x_j ≥ a] on {0, …, N−1}^M for j < M and 0 ≤ a ≤ N, where a
  proper stable compression scheme sends each realisable sample s to a subsample κ(s) of at most k
  examples and to some ρ(s) in the class consistent with s, with ρ(t) = ρ(s) whenever κ(s) ⊆ t ⊆ s;
  one of size 2⌊M/2⌋ + 1 exists; for N ≥ 3 each has size at least M; for odd M and N ≥ 3, and for N
  = 3, one of size k exists if and only if M ≤ k; for N = 2 each has size at least ⌈M/2⌉ and one of
  size ⌊M/2⌋ + 1 exists -/
def ThresholdCompression : Prop :=
  (∀ M N : ℕ, 0 < M → HasScheme M N (2 * (M / 2) + 1)) ∧
  (∀ M N k : ℕ, 0 < M → 3 ≤ N → HasScheme M N k → M ≤ k) ∧
  (∀ M N k : ℕ, M % 2 = 1 → 3 ≤ N → (HasScheme M N k ↔ M ≤ k)) ∧
  (∀ M k : ℕ, 0 < M → (HasScheme M 3 k ↔ M ≤ k)) ∧
  (∀ M k : ℕ, 0 < M → HasScheme M 2 k → (M + 1) / 2 ≤ k) ∧
  (∀ M : ℕ, 0 < M → HasScheme M 2 (M / 2 + 1))

end B0025.Statements

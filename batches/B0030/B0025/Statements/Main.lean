module

public import B0023.Statements.Basic

@[expose] public section

namespace B0025.Statements
open B0023.Statements

def cut {M N : ℕ} (j : Fin M) (t : ℕ) (x : Fin M → Fin N) : Bool := decide (t ≤ (x j : ℕ))

def Thresholds (M N : ℕ) : Type := {f : (Fin M → Fin N) → Bool // ∃ j t, t ≤ N ∧ f = cut j t}

def fits {M N : ℕ} (z : (Fin M → Fin N) × Bool) (h : Thresholds M N) : Prop := h.1 z.1 = z.2

def HasScheme (M N k : ℕ) : Prop := Nonempty (Compression Unit (fits (M := M) (N := N)) k)

/-- R0065 Proper stable compression of one-sided thresholds on single coordinates of the grid
  [N]^M needs exactly M examples when N = 3, or when M is odd and N ≥ 3: for all natural numbers M,
  N and k, let the grid [N]^M be the set of maps x from {0, …, M−1} to {0, …, N−1} and let H_{M, N}
  be the class of functions h_{j, a} from the grid to {true, false}, for j < M and 0 ≤ a ≤ N, with
  h_{j, a}(x) true exactly if a ≤ x_j (so a = 0 gives the constant function true and a = N the
  constant function false); a labelled example (x, y), with x in the grid and y true or false, is
  fitted by h in H_{M, N} when h(x) = y; a sample is a finite set of labelled examples and is
  realisable if some h in H_{M, N} fits all of them; a proper stable compression scheme of size k
  maps each realisable sample s to a subsample κ(s) ⊆ s of at most k examples and to some ρ(s) in
  H_{M, N} that fits every example of s, such that ρ(t) = ρ(s) for every sample t with κ(s) ⊆ t ⊆ s;
  then for M ≥ 1 and every N such a scheme of size 2⌊M/2⌋ + 1 exists; for M ≥ 1 and N ≥ 3 every such
  scheme has size at least M; for odd M and N ≥ 3, and for M ≥ 1 and N = 3, such a scheme of size k
  exists if and only if M ≤ k; for M ≥ 1 and N = 2 every such scheme has size at least ⌈M/2⌉ and one
  of size ⌊M/2⌋ + 1 exists -/
def ThresholdCompression : Prop :=
  (∀ M N : ℕ, 0 < M → HasScheme M N (2 * (M / 2) + 1)) ∧
  (∀ M N k : ℕ, 0 < M → 3 ≤ N → HasScheme M N k → M ≤ k) ∧
  (∀ M N k : ℕ, M % 2 = 1 → 3 ≤ N → (HasScheme M N k ↔ M ≤ k)) ∧
  (∀ M k : ℕ, 0 < M → (HasScheme M 3 k ↔ M ≤ k)) ∧
  (∀ M k : ℕ, 0 < M → HasScheme M 2 k → (M + 1) / 2 ≤ k) ∧
  (∀ M : ℕ, 0 < M → HasScheme M 2 (M / 2 + 1))

end B0025.Statements

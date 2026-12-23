module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0041.Statements

noncomputable section

def defectCount {X : Type*} {d : ℕ} (s : Fin d → Equiv.Perm X) : ℕ :=
  Nat.card {p : X × Fin d × Fin d //
    p.2.1 < p.2.2 ∧ s p.2.1 (s p.2.2 p.1) ≠ s p.2.2 (s p.2.1 p.1)}

def changeCount {X : Type*} {d : ℕ} (s t : Fin d → Equiv.Perm X) : ℕ :=
  Nat.card {p : Fin d × X // s p.1 p.2 ≠ t p.1 p.2}

def PairwiseCommuting {X : Type*} {d : ℕ} (t : Fin d → Equiv.Perm X) : Prop :=
  ∀ i j, t i * t j = t j * t i

def skipShift {d k : ℕ} (i : Fin d) (x : Fin d → ZMod k) : Fin d → ZMod k :=
  if x + Pi.single i 1 = 0 then Pi.single i 1 else x + Pi.single i 1

/-- R0094 Almost commuting d-tuples of permutations are within O(δ^{1/d}) of commuting d-tuples in
  normalised Hamming distance, with optimal exponent 1/d, for every d ≥ 2: with d_H the normalised
  Hamming distance, for every d ≥ 2 there is a natural number C such that for every n ≥ 1 all
  permutations s_0, …, s_{d−1} of {0, …, n−1} have pairwise commuting permutations t_0, …, t_{d−1}
  of the same set with (Σ_i d_H(s_i, t_i))^d ≤ C·δ, where δ = Σ_{i<j} d_H(s_i s_j, s_j s_i); and for
  all d ≥ 2 and k ≥ 2 the permutations s_i of the N = k^d − 1 nonzero points of (ℤ/k)^d that add the
  i-th unit vector e_i, except that s_i sends −e_i to e_i, have δ = 3d(d − 1)/(2N), while all
  pairwise commuting permutations t_0, …, t_{d−1} of these points have Σ_i d_H(s_i, t_i) ≥
  k^{d−1}/(8(d + 1)N) -/
def AlmostCommutingPermutations : Prop :=
  (∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ (n : ℕ) (s : Fin d → Equiv.Perm (Fin n)),
    ∃ t : Fin d → Equiv.Perm (Fin n), PairwiseCommuting t ∧
      changeCount s t ^ d ≤ C * n ^ (d - 1) * defectCount s) ∧
  (∀ d k : ℕ, 2 ≤ d → 2 ≤ k →
    ∃ s : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0},
      (∀ i x, (s i x).1 = skipShift i x.1) ∧
      defectCount s = 3 * d.choose 2 ∧
      ∀ t : Fin d → Equiv.Perm {x : Fin d → ZMod k // x ≠ 0}, PairwiseCommuting t →
        k ^ (d - 1) ≤ 8 * (d + 1) * changeCount s t)

end

end B0041.Statements

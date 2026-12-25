module

public import B0041.Statements.Main
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace B0065.Statements

open B0041.Statements

noncomputable section

universe u

def torsionCount {X : Type*} {m l : ℕ} (q : Fin l → ℕ)
    (s : Fin (m + l) → Equiv.Perm X) : ℕ :=
  Nat.card {p : Fin l × X // (s (Fin.natAdd m p.1) ^ q p.1) p.2 ≠ p.2}

def relatorCount {X : Type*} {m l : ℕ} (q : Fin l → ℕ)
    (s : Fin (m + l) → Equiv.Perm X) : ℕ :=
  defectCount s + torsionCount q s

def SatisfiesRelations {X : Type*} {m l : ℕ} (q : Fin l → ℕ)
    (t : Fin (m + l) → Equiv.Perm X) : Prop :=
  PairwiseCommuting t ∧ ∀ ν, t (Fin.natAdd m ν) ^ q ν = 1

/-- R0137 Finitely generated abelian groups of torsion-free rank m ≥ 2 have degree of polynomial
  stability at most m: with d_H the normalised Hamming distance, for all m ≥ 2, l and positive
  integers q_0, …, q_{l−1} there is a natural number C such that for every n ≥ 1 all permutations
  s_0, …, s_{m+l−1} of {0, …, n−1} have pairwise commuting permutations t_0, …, t_{m+l−1} of the
  same set with t_{m+ν}^{q_ν} = id for every ν < l and (Σ_i d_H(s_i, t_i))^m ≤ C·δ, where δ =
  Σ_{i<j} d_H(s_i s_j, s_j s_i) + Σ_ν d_H(s_{m+ν}^{q_ν}, id) -/
def AbelianGroupPolynomialStability : Prop :=
  ∀ m l : ℕ, 2 ≤ m → ∀ q : Fin l → ℕ, (∀ ν, 1 ≤ q ν) → ∃ C : ℕ,
    ∀ (n : ℕ) (s : Fin (m + l) → Equiv.Perm (Fin n)),
      ∃ t : Fin (m + l) → Equiv.Perm (Fin n), SatisfiesRelations q t ∧
        changeCount s t ^ m ≤ C * n ^ (m - 1) * relatorCount q s

/-- R0138 Finitely generated abelian groups of torsion-free rank at most 1 have degree of polynomial
  stability 1: with d_H and δ as in R0137, for all m ≤ 1, l and positive integers q_0, …, q_{l−1}
  there is a natural number C such that for every n ≥ 1 all permutations s_0, …, s_{m+l−1} of {0, …,
  n−1} have pairwise commuting permutations t_0, …, t_{m+l−1} of the same set with t_{m+ν}^{q_ν} =
  id for every ν < l and Σ_i d_H(s_i, t_i) ≤ C·δ -/
def AbelianGroupLinearStability : Prop :=
  ∀ m l : ℕ, m ≤ 1 → ∀ q : Fin l → ℕ, (∀ ν, 1 ≤ q ν) → ∃ C : ℕ,
    ∀ (n : ℕ) (s : Fin (m + l) → Equiv.Perm (Fin n)),
      ∃ t : Fin (m + l) → Equiv.Perm (Fin n), SatisfiesRelations q t ∧
        changeCount s t ≤ C * relatorCount q s

/-- R0139 Finitely generated abelian groups of torsion-free rank m ≥ 2 have degree of polynomial
  stability at least m: with d_H and δ as in R0137, for all m ≥ 2, k ≥ 2, l and natural numbers q_0,
  …, q_{l−1}, the permutations s_0, …, s_{m+l−1} of the N = k^m − 1 nonzero points of (ℤ/k)^m such
  that s_i for i < m adds the i-th unit vector e_i, except that s_i sends −e_i to e_i, and s_{m+ν} =
  id for ν < l have δ = 3m(m − 1)/(2N), while all pairwise commuting permutations t_0, …, t_{m+l−1}
  of these points with t_{m+ν}^{q_ν} = id for every ν < l have Σ_i d_H(s_i, t_i) ≥ k^{m−1}/(8(m +
  1)N) -/
def AbelianGroupExponentOptimal : Prop :=
  ∀ m l k : ℕ, 2 ≤ m → 2 ≤ k → ∀ q : Fin l → ℕ,
    ∃ s : Fin (m + l) → Equiv.Perm {x : Fin m → ZMod k // x ≠ 0},
      (∀ i x, (s (Fin.castAdd l i) x).1 = skipShift i x.1) ∧ (∀ ν, s (Fin.natAdd m ν) = 1) ∧
      relatorCount q s = 3 * m.choose 2 ∧
      ∀ t : Fin (m + l) → Equiv.Perm {x : Fin m → ZMod k // x ≠ 0}, SatisfiesRelations q t →
        k ^ (m - 1) ≤ 8 * (m + 1) * changeCount s t

/-- R0140 The free abelian group ℤ^r with r ≥ 2 has degree of polynomial stability at least 2 in the
  model that allows adding points: for natural numbers k ≥ 1 and d, on X = ℤ/2k × ℤ/2k × ℤ/2 let
  s_0(x, y, e) = (x + 1, y, e), let s_1(x, y, e) = (x, y + 1, e + 1) if y = 2k − 1 and x < k,
  residues read in {0, …, 2k − 1}, and s_1(x, y, e) = (x, y + 1, e) otherwise, and let s_i = id for
  2 ≤ i < d + 2; then the number of triples (p, i, j) with p ∈ X, i < j < d + 2 and s_i(s_j(p)) ≠
  s_j(s_i(p)) is 4, and for every set Y, every injective map ι : X → Y and all pairwise commuting
  permutations t_0, …, t_{d+1} of Y the number of pairs (i, p) with i < d + 2, p ∈ X and ι(s_i(p))
  ≠ t_i(ι(p)) is at least 2k -/
def FlexibleCommutingLowerBound : Prop :=
  ∀ k d : ℕ, 1 ≤ k →
    ∃ s : Fin (d + 2) → Equiv.Perm (ZMod (2 * k) × ZMod (2 * k) × ZMod 2),
      (∀ p, s 0 p = (p.1 + 1, p.2.1, p.2.2)) ∧
      (∀ p, s 1 p = (p.1, p.2.1 + 1, p.2.2 + if p.2.1 = -1 ∧ p.1.val < k then 1 else 0)) ∧
      (∀ i : Fin (d + 2), 2 ≤ i.val → s i = 1) ∧
      defectCount s = 4 ∧
      ∀ (Y : Type u) (ι : ZMod (2 * k) × ZMod (2 * k) × ZMod 2 ↪ Y)
        (t : Fin (d + 2) → Equiv.Perm Y), PairwiseCommuting t →
          2 * k ≤ Nat.card {p : Fin (d + 2) × (ZMod (2 * k) × ZMod (2 * k) × ZMod 2) //
            ι (s p.1 p.2) ≠ t p.1 (ι p.2)}

end

end B0065.Statements

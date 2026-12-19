module

public import B0027.Statements.Basic

@[expose] public section

namespace B0027.Statements
open B0023.Statements

/-- R0067 Strongly stable proper compression of tuples of point functions needs exactly
  ⌈b(n−1)/2⌉ examples: for all natural numbers n ≥ 1, b and k, let H be the class of b-tuples
  (h_0, …, h_{b−1}) of points of {0, …, n−1}; a labelled example (x, y) on coordinate i, with
  x in {0, …, n−1} and y true or false, is consistent with a tuple h in H when y is true
  exactly if x = h_i; a sample s assigns to each i < b a finite set s_i of labelled examples
  on coordinate i and is realisable if some tuple in H is consistent with all of them; a
  proper stable compression scheme of size k maps each realisable sample s to a subsample
  κ(s), with κ(s)_i ⊆ s_i for every i and at most k examples in total over all i, and to a
  tuple ρ(s) in H consistent with s, such that ρ(t) = ρ(s) for every sample t with
  κ(s)_i ⊆ t_i ⊆ s_i for every i; the scheme is strongly stable if moreover κ(t) = κ(s) for
  every such t; a strongly stable such scheme of size k exists if and only if b(n−1) ≤ 2k -/
def StrongProperStableCompression : Prop :=
  ∀ n b k : ℕ, 0 < n →
    (Nonempty (StrongCompression (Fin b) (point (X := Fin n)) k) ↔ b * (n - 1) ≤ 2 * k)

/-- R0068 Equal VC dimension and hollow star number with proper stable compression sizes more
  than any constant factor apart: for natural numbers n_i indexed by a finite set, the class
  of tuples with blocks of sizes n_i has as domain the pairs (i, x) with x in
  {0, …, n_i − 1}, and each of its hypotheses h picks a point h_i of {0, …, n_i − 1} for every
  i and labels (i, x) true exactly if x = h_i; A_m has the m blocks i < m, each of size m,
  and B_m has one block of size m and m − 1 blocks of size 2; for such a class C with domain
  D, a labelled example (x, y), with x in D and y true or false, is consistent with h in C
  when h labels x by y; the VC dimension of C is Mathlib's Finset.vcDim of the family of the
  sets {x in D : h labels x true} for h in C, that is the largest size of a set S ⊆ D such
  that every subset of S is S ∩ A for some set A of the family; a sequence of k labelled
  examples, k a natural number, is realisable if some h in C is consistent with each of its
  entries, and it is a hollow star if it is not realisable while every sequence obtained
  from it by flipping exactly one label is realisable; C has hollow star number m if some
  hollow star has length m and every hollow star has length at most m; a sample is a finite
  set of labelled examples, realisable if some h in C is consistent with all of them; a
  proper stable compression scheme of size k for C maps each realisable sample s to a
  subsample κ(s) ⊆ s of at most k examples and to some ρ(s) in C consistent with s, such
  that ρ(t) = ρ(s) for every sample t with κ(s) ⊆ t ⊆ s, and it is strongly stable if
  moreover κ(t) = κ(s) for every such t; then for every natural number c there is m ≥ 2 such
  that A_m and B_m both have VC dimension m and hollow star number m, B_m has a proper stable
  compression scheme of size m that is strongly stable, and every proper stable compression
  scheme of size k for A_m has c·m < k -/
def TwoFamilies : Prop :=
  ∀ c : ℕ, ∃ m, 2 ≤ m ∧
    vcDimOf (evalA m) = m ∧ vcDimOf (evalB m) = m ∧
    HollowStarNumber (evalA m) m ∧ HollowStarNumber (evalB m) m ∧
    Nonempty (StrongCompression Unit (fitsOf (evalB m)) m) ∧
    ∀ k, Nonempty (Compression Unit (fitsOf (evalA m)) k) → c * m < k

end B0027.Statements

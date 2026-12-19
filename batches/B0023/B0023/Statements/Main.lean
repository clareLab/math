module

public import B0023.Statements.Basic

@[expose] public section

namespace B0023.Statements

/-- R0063 Proper stable compression of tuples of point functions needs exactly ⌈b(n−1)/2⌉
  examples: for all natural numbers n ≥ 1, b and k, let H be the class of b-tuples (h_0, …,
  h_{b−1}) of points of {0, …, n−1}; a labelled example (x, y) on coordinate i, with x in {0,
  …, n−1} and y true or false, is consistent with a tuple h in H when y is true exactly if x =
  h_i; a sample s assigns to each i < b a finite set s_i of labelled examples on coordinate i
  and is realisable if some tuple in H is consistent with all of them; a proper stable
  compression scheme of size k maps each realisable sample s to a subsample κ(s), with κ(s)_i
  ⊆ s_i for every i and at most k examples in total over all i, and to a tuple ρ(s) in H
  consistent with s, such that ρ(t) = ρ(s) for every sample t with κ(s)_i ⊆ t_i ⊆ s_i for
  every i; such a scheme exists if and only if b(n−1) ≤ 2k -/
def ProperStableCompression : Prop :=
  ∀ n b k : ℕ, 0 < n →
    (Nonempty (Compression (Fin b) (point (X := Fin n)) k) ↔ b * (n - 1) ≤ 2 * k)

end B0023.Statements

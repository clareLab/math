module

public import B0198.RamifiedCharacters.Algebra.Polarization

public section

namespace B0198.RamifiedCharacters

variable {V : Type} [AddCommGroup V] (q : Refinement V)

set_option maxHeartbeats 1000000 in
theorem endpoint_values : Statements.EndpointValues := by
  intro V _ q lam t p m l n α hn
  cases lam <;> cases t <;> constructor <;>
    simp [endpoint, bit, interchange, sign, cochain, translate, pair, top, contraction,
      correction, central, sub_eq_add_neg, q.add, q.add_right, q.neg_left, q.neg_right,
      q.polar, q.quadratic_neg,
      q.diagonal, q.zero_left, q.zero_right, q.quadratic_zero, q.symm] <;>
    grind

end B0198.RamifiedCharacters

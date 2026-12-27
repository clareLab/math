module

public import B0146.Cayley.Main
public import B0146.Kazhdan.Abelianization
public import B0146.Statements.Main

public section

namespace B0146

theorem R0357 : Statements.CayleyRankDependenceTwo :=
  cayley_rank_dependence_two

theorem R0358 : Statements.NoPrimeUniformKazhdanExtension :=
  no_prime_uniform_kazhdan_extension

#print axioms R0357
#print axioms R0358

end B0146

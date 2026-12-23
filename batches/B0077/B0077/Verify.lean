module

public import B0077.Antisymmetric.State
public import B0077.Choi.Main
public import B0077.Determinant.Main
public import B0077.ProductBasis.Approximation
public import B0077.ProductBasis.Main
public import B0077.Statements.Main

public section

namespace B0077

theorem R0166 : Statements.ProductBasisEntropyBound :=
  productBasisEntropyBound

theorem R0167 : Statements.SublinearEntropyIffProductApproximation :=
  sublinearEntropyIffProductApproximation

theorem R0168 : Statements.AntisymmetricStateLowerBound :=
  antisymmetricStateLowerBound

theorem R0169 : Statements.ChoiEntropyIffProductUnitaryApproximation :=
  choiEntropyIffProductUnitaryApproximation

theorem R0170 : Statements.LogarithmicCoefficientCost :=
  logarithmicCoefficientCost

#print axioms R0166
#print axioms R0167
#print axioms R0168
#print axioms R0169
#print axioms R0170

end B0077

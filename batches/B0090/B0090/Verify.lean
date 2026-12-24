module

public import B0090.Dyadic
public import B0090.LowerBound
public import B0090.Statements.Main
public import B0090.UpperBound

public section

namespace B0090

theorem R0207 : Statements.ArrayCompression :=
  arrayCompression

theorem R0208 : Statements.ArrayCompressionLowerBound :=
  arrayCompressionLowerBound

theorem R0209 : Statements.DyadicBoxCompression :=
  dyadicBoxCompression

#print axioms R0207
#print axioms R0208
#print axioms R0209

end B0090

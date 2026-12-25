module

public import B0120.CharacterSharpness
public import B0120.Heisenberg.DiagonalShiftSharpness
public import B0120.Heisenberg.CommonShiftRank
public import B0120.Incoherent.RankBound
public import B0120.OrbitIntersection
public import B0120.GaussCirculant.RankBound
public import B0120.Statements.Main

public section

namespace B0120

theorem R0286 : Statements.RankUncertaintyIncoherent :=
  rankUncertaintyIncoherent

theorem R0287 : Statements.RankUncertaintyCharacters :=
  rankUncertaintyCharacters

theorem R0288 : Statements.GaussCirculantRankBound :=
  gaussCirculantRankBound

theorem R0289 : Statements.OrbitIntersection :=
  orbitIntersection

theorem R0290 : Statements.HeisenbergDiagonalShiftRank :=
  heisenbergDiagonalShiftRank

theorem R0291 : Statements.HeisenbergCommonShift :=
  heisenbergCommonShift

#print axioms R0286
#print axioms R0287
#print axioms R0288
#print axioms R0289
#print axioms R0290
#print axioms R0291

end B0120

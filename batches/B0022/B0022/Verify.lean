module

public import B0022.Game
public import B0022.Alternation
public import B0022.Statements.Main

public section

namespace B0022

theorem R0061 : Statements.TwoGameSolver :=
  solver

#print axioms R0061

theorem R0062 : Statements.RoundGameSolver :=
  Alternation.solver

#print axioms R0062

end B0022

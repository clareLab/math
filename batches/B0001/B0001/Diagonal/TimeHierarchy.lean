import Mathlib
import B0001.Statements.Diagonal
import B0001.Diagonal.Exp
import B0001.Diagonal.Diag

namespace B0001

theorem diagLangInEXP : B0001.Statements.Diagonal.DiagLangInEXP :=
  Diagonal.diagLangInEXP

theorem diagLangNotInP : B0001.Statements.Diagonal.DiagLangNotInP :=
  Diagonal.diagLangNotInP

theorem expNotSubsetP : B0001.Statements.Diagonal.ExpNotSubsetP :=
  ⟨B0001.Statements.Diagonal.diagLang, diagLangInEXP, diagLangNotInP⟩

theorem diagErrsInfinitelyOften : B0001.Statements.Diagonal.DiagErrsInfinitelyOften :=
  Diagonal.diagErrsInfinitelyOften

end B0001

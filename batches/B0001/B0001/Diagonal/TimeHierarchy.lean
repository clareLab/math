import Mathlib
import B0001.Statements.Diagonal
import B0001.Diagonal.Exp
import B0001.Diagonal.Diag

namespace B0001

theorem expNotSubsetP : B0001.Statements.Diagonal.ExpNotSubsetP :=
  ⟨B0001.Statements.Diagonal.diagLang, Diagonal.diagLangInEXP, Diagonal.diagLangNotInP⟩

end B0001

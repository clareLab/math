import B0001.Search.ToDecision
import B0001.Search.Gives
import B0001.Search.CodeDecider

namespace B0001

open B0001.Statements.PNP

theorem searchGivesPEqNP : SearchGivesPEqNP :=
  fun h => HeadBit.codeDeciderIff.1 (Search.searchGivesCode h)

theorem searchIff : SearchIff :=
  ⟨searchGivesPEqNP, searchToDecision⟩

end B0001

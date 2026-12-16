import Mathlib
import B0001.Statements.Search
import B0001.CookLevin.PNP
import B0001.Search.Oracle
import B0001.Search.Ctl
import B0001.Search.Pre
import B0001.Search.Sat

namespace B0001

open B0001.Statements.PNP

namespace Search

open Turing Computability

theorem srch_polyTime {d : List Bool → Bool}
    (Md : TM2ComputableInPolyTime (encodingList Bool).encode encodingBoolBool.encode d)
    (o₀ o₁ w : ℕ) : PolyTimeFun (srchF d o₀ o₁ w) := by
  obtain ⟨P, hP⟩ := srch_hyp Md o₀ o₁ w
  exact ⟨Oracle.orPoly (ctl o₀ o₁ w) Md (srchF d o₀ o₁ w) P hP⟩

end Search

theorem searchToDecision : SearchToDecision := by
  rintro hEq V p ⟨M⟩
  obtain ⟨d, ⟨Md⟩, hd⟩ := hEq SATLang satInNP
  exact ⟨Search.srchF d (CL.cOff M.tm M.tm.k₀ none)
      (CL.cOff M.tm M.tm.k₀ (some (CL.inA M (.inr true)))) (CL.cK M.tm) ∘ Search.preF M p,
    polyTimeComp _ _ (Search.prePolyTime M p) (Search.srch_polyTime Md _ _ _),
    Search.search_correct M p hd⟩

end B0001

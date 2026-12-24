module

public import B0001.Statements.PNP
public import Mathlib.Computability.TuringMachine.Computable
public import B0001.TM2.Comp
public import B0001.TM2.Proj
public import B0001.CookLevin.SatTM

@[expose] public section

noncomputable section

namespace B0001

open B0001.Statements.PNP Turing Computability StateTransition

theorem polyTimeComp : PolyTimeComp := fun _ _ ⟨M₁⟩ ⟨M₂⟩ => ⟨TMComp.compPoly M₁ M₂ false⟩

theorem karpTrans : KarpTrans := by
  rintro L₁ L₂ L₃ ⟨f, hf, hf'⟩ ⟨g, hg, hg'⟩
  exact ⟨g ∘ f, polyTimeComp f g hf hg, fun x => (hf' x).trans (hg' (f x))⟩

theorem pClosedKarp : PClosedKarp := by
  rintro L₁ L₂ ⟨f, ⟨Mf⟩, hf⟩ ⟨d, ⟨Md⟩, hd⟩
  exact ⟨d ∘ f, ⟨TMComp.compPoly Mf Md false⟩, fun x => (hd (f x)).trans (hf x).symm⟩

theorem pSubsetNP : PSubsetNP := by
  rintro L ⟨d, ⟨Md⟩, hd⟩
  refine ⟨d ∘ Prod.fst, 0, ⟨TMComp.compPoly Proj.projPoly Md false⟩, fun x => ?_⟩
  simp_all

theorem satPIffPEqNP_of_cookLevin : CookLevin → SatPIffPEqNP := by
  rintro ⟨hNP, hHard⟩
  constructor
  · intro hP L hL
    exact pClosedKarp L SATLang (hHard L hL) hP
  aesop

theorem satInNP : SatInNP :=
  SatTM.satInNP

end B0001

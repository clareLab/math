module

public import B0060.BI.Main
public import B0060.Separation.Direct
public import B0127.Gadget.QaModel
public import B0127.Halting.Approximate
public import B0127.Halting.Tracial
public import NonmatricialTrace.Main

@[expose] public section

namespace B0127

open B0060 B0060.Statements Statements

universe u

theorem solvableIn_iff_not_hasGadget {Q : Model.{u}} {I : ConstraintSystem}
    {e : BI.Const I ≃ Fin (Nat.card (BI.Const I))} (R : GadgetCharFor Q I e)
    (orac : Bool) : SolvableIn Q I ↔ ¬ HasGadget Q orac (BI.B I e) := by
  cases orac
  · exact R.2.2.1
  · exact R.2.1

theorem approx_tracial_separation :
    ∃ I : ConstraintSystem, SolvableIn faithfulTraceModel.{u} I ∧ ¬ SolvableIn qaModel.{u} I ∧
      ∀ (e : BI.Const I ≃ Fin (Nat.card (BI.Const I))) (orac : Bool),
        HasGadget qaModel.{u} orac (BI.B I e) ∧
          ¬ HasGadget faithfulTraceModel.{u} orac (BI.B I e) ∧
          ¬ HasGadget traceModel.{u} orac (BI.B I e) ∧
          ¬ HasGadget cstarModel.{u} orac (BI.B I e) := by
  obtain ⟨d, hq, S, hS⟩ := NonmatricialTrace.Tracial.separation_tracial_attained
  have hf : SolvableIn faithfulTraceModel.{u} (gameSystem d.syncGame) :=
    solvableIn_faithfulTraceModel_of_value_eq_one S hS
  have hqa : ¬ SolvableIn qaModel.{u} (gameSystem d.syncGame) := fun h => by
    have h1 := three_quarters_le_syncValue h
    have h2 := MIPRE.syncValue_le_quantumValue d.syncGame
    have h3 : MIPRE.quantumValue d.syncGame.toGame ≤ 1 / 2 := hq
    linarith
  have hc : SolvableIn cstarModel.{u} (gameSystem d.syncGame) := by
    obtain ⟨𝒜, i, h𝒜, p, hp⟩ := hf
    exact ⟨𝒜, i, h𝒜.1, p, hp⟩
  refine ⟨gameSystem d.syncGame, hf, hqa, fun e orac => ?_⟩
  have Rqa := gadgetCharFor_qa (gameSystem d.syncGame) e
  obtain ⟨-, Rf, Rc⟩ := BI.gadgetCharStatement.{u} (gameSystem d.syncGame) e
  refine ⟨?_, (solvableIn_iff_not_hasGadget Rf orac).mp hf, fun h => ?_,
    (solvableIn_iff_not_hasGadget Rc orac).mp hc⟩
  · by_contra h
    exact hqa ((solvableIn_iff_not_hasGadget Rqa orac).mpr h)
  · exact (solvableIn_iff_not_hasGadget Rc orac).mp hc (trace_gadget_iff.1.mp h)

end B0127

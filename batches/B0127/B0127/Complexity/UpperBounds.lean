module

public import B0127.Complexity.Enumerable
public import B0127.Complexity.PiThree
public import B0127.Complexity.Tracial

@[expose] public section

namespace B0127

open B0060.Statements Statements

universe u

theorem upper_bounds :
    (∀ orac : Bool, IsPiTwo (HasGadgetCode faithfulTraceModel.{u} orac) ∧
      IsPiTwo (HasGadgetCode traceModel.{u} orac) ∧ IsPiTwo (HasGadgetCode cstarModel.{u} orac) ∧
      IsPiThree (HasGadgetCode qaModel.{u} orac)) ∧
    REPred (HasGadgetCode cstarModel.{u} true) ∧
    REPred fun c => c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c :=
  ⟨fun orac => ⟨isPiTwo_faithfulTraceModel orac, isPiTwo_traceModel orac,
    isPiTwo_cstarModel orac, isPiThree_qaModel orac⟩, rePred_hasGadget_oracular,
    rePred_hasGadget_arity⟩

end B0127

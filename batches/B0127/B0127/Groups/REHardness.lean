module

public import B0127.Groups.MachineCode

@[expose] public section

namespace B0127

open B0060.Statements Statements

universe u

theorem re_hardness :
    (∀ orac : Bool,
      IsREHardOn StructCode.IsBinaryFive (HasGadgetCode qaModel.{u} orac) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode faithfulTraceModel.{u} orac) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode traceModel.{u} orac) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode cstarModel.{u} orac)) ∧
      (REPred (HasGadgetCode cstarModel.{u} true) ∧
        IsREHardOn StructCode.IsBinaryFive (HasGadgetCode cstarModel.{u} true)) ∧
      REPred (fun c => c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c) ∧
        IsREHardOn StructCode.IsBinaryFive
          (fun c => c.ArityAtMostTwo ∧ HasGadgetCode cstarModel.{u} false c) :=
  Groups.re_hardness_of_tripleReduction fun _ hS =>
    Groups.tripleReduction_of_machineFamily (Groups.machineFamily_of_rePred hS)

end B0127

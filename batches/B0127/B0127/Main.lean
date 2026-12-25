module

public import B0127.Complexity.Classification
public import B0127.Gadget.QaModel
public import B0127.Halting.Separation
public import B0127.Separation.ApproxSolution

@[expose] public section

namespace B0127

universe u

theorem qa_gadget_char : Statements.QaGadgetChar.{u} :=
  ⟨fun _ _ h => finDimModel.qaModel h, fun _ _ h => qaModel.faithfulTraceModel h,
    fun I e => gadgetCharFor_qa I e⟩

theorem model_separation : Statements.ModelSeparation.{u} :=
  ⟨fin_dim_approx_separation, approx_tracial_separation⟩

end B0127

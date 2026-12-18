module

public import B0016.Main.Leaves
public import B0016.Poly.TabGen
public import B0016.Poly.NestGen

@[expose] public section

namespace B0016

open B0016.Statements

theorem stagesPoly : StagesPoly :=
  ⟨Poly.tabRedG_polyMap, Poly.nest_polyMap⟩

theorem sqrtAdvantageToSD_holds : SqrtAdvantageToSD :=
  sqrtAdvantageToSD_of stagesPoly leavesSound

end B0016

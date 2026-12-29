module

public import B0182.Range.Classification
public import B0182.Statements.Main

public section

namespace B0182

theorem R0467 : Statements.TorsionClassification :=
  torsionClassification

theorem R0468 : Statements.AbramovClassification :=
  abramovClassification

theorem R0469 : Statements.FamilyClassification :=
  familyClassification

theorem R0470 : Statements.NonAbramovQuotients :=
  nonAbramovQuotients

#print axioms R0467
#print axioms R0468
#print axioms R0469
#print axioms R0470

end B0182

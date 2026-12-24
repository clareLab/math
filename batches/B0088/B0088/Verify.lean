module

public import B0088.Main
public import B0088.Statements.Main

public section

namespace B0088

theorem R0200 : Statements.LogarithmicCayleySparsifiers :=
  logarithmic_cayley_sparsifiers

theorem R0201 : Statements.QuantumCutSparsifiers :=
  quantum_cut_sparsifiers

theorem R0202 : Statements.LogarithmicTotalImportance :=
  logarithmic_total_importance

theorem R0203 : Statements.ConnectivityThresholdFails :=
  connectivity_threshold_fails

#print axioms R0200
#print axioms R0201
#print axioms R0202
#print axioms R0203

end B0088

module

public import B0170.Qubit.OpenSet
public import B0170.ThreeParty.Padding
public import B0170.Transfer.Main

@[expose] public section

namespace B0170
open Statements

theorem single_inequality_threshold : SingleInequalityThreshold := by
  refine ⟨?_, fun k => ⟨isHolographicEntropyInequality_ineq3pad k, ineq3pad_grouped k,
    ineq3pad_boundary k⟩⟩
  intro V L _ _ _ _ w h hL hs hn hP hS
  exact isMinCutTable_minGeneralizedEntropy_of_card_le_three hL hs hn hP hS

theorem five_party_violation_open_set : RobustFivePartyViolation :=
  ⟨funext bulkBase4_state152_eq_bulk5, minGeneralizedEntropy_star_state152,
    robust_five_party_violation⟩

end B0170

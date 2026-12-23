module

public import B0047.Cut.Instances
public import B0067.Realisation.Entropy

@[expose] public section

namespace B0067

open B0047

theorem linear_code_realisation : Statements.LinearCodeRealisation := by
  refine ⟨isHEI_ineq5, Register, inferInstance, inferInstance, place, code, card_register,
    finrank_code, entropy_code_eq, (congrArg ineq5Left (funext entropy_code_eq)).trans ?_,
    (congrArg ineq5Right (funext entropy_code_eq)).trans ?_⟩
  · have h := ineq5Left_boundary5
    simp only [ineq5Left] at h ⊢
    linarith
  · have h := ineq5Right_boundary5
    simp only [ineq5Right] at h ⊢
    linarith

end B0067

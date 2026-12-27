module

public import B0017.Witness

@[expose] public section

namespace B0017.Witness
open B0017.Statements

theorem setIneqT_bits : setIneqT bits = 1 := by
  decide +kernel

theorem separated : setIneqT witnessEntropy = 1 ∧ witnessEntropy ∉ closedCone IsRankFunction := by
  have eq : witnessEntropy = fun s => (bits s : ℝ) := funext witnessEntropy_eq
  have hT : setIneqT witnessEntropy = 1 := by
    rw [eq, setIneqT_cast, setIneqT_bits, Int.cast_one]
  refine ⟨hT, fun mem => ?_⟩
  have le : setIneqT witnessEntropy ≤ 0 := mixed_nonpos mem
  rw [hT] at le
  exact one_pos.not_ge le

end B0017.Witness

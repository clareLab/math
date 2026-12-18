module

public import B0017.Witness

@[expose] public section

namespace B0017.Witness
open B0017.Statements

theorem score_bits : setScore bits = 1 := by
  decide +kernel

theorem separated : setScore witnessEntropy = 1 ∧ witnessEntropy ∉ closedCone IsRankFunction := by
  have eq : witnessEntropy = fun s => (bits s : ℝ) := funext witnessEntropy_eq
  have hscore : setScore witnessEntropy = 1 := by
    rw [eq, setScore_cast, score_bits, Int.cast_one]
  refine ⟨hscore, fun mem => ?_⟩
  have le : setScore witnessEntropy ≤ 0 := mixed_nonpos mem
  rw [hscore] at le
  exact one_pos.not_ge le

end B0017.Witness

module

public import B0044.PartialShifts
public import B0044.StabilityBound
public import B0044.Statements.Main

@[expose] public section

namespace B0044

universe u

theorem almostCommutingRankDistance : Statements.AlmostCommutingRankDistance.{u} := by
  refine ⟨fun m hm F _ => ⟨shift_commutator_rank m F hm, shift_rank_sum m F hm⟩,
    fun m hm F _ => ?_, fun F _ ε δ hε H => delta_le_of_stable ε δ hε H⟩
  intro A B
  rw [show A = partialMapMatrix F (secondShift m) from
      Matrix.ext fun p q => if_congr (secondShift_eq_some m p q).symm rfl rfl,
    show B = partialMapMatrix F (firstShift m) from
      Matrix.ext fun p q => if_congr (firstShift_eq_some m p q).symm rfl rfl]
  refine ⟨partialShift_commutator_rank m hm F, fun A' B' hc => ?_⟩
  have := (Nat.cast_le (α := ℝ)).mpr (partialShift_rank_sum m hm F A' B' hc)
  push_cast at this
  linarith

end B0044

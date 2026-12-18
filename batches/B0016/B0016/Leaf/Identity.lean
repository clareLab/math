module

public import B0016.Info.Bias

@[expose] public section

namespace B0016

open B0016.Statements Real

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]

theorem entropy_coordJoint_chanDistr {W : (ι → Bool) → β → ℝ} (hW : ∀ x, IsDistr (W x)) (j : ι) :
    entropy (coordJoint (chanDistr W) j) =
      entropy (marg₂ (chanDistr W)) + 1 - mi (coordJoint (chanDistr W) j) := by
  have h1 : entropy (marg₁ (coordJoint (chanDistr W) j)) = 1 :=
    entropy_marg₁_half (marg₁_coordJoint_chanDistr hW j)
  have h2 := marg₂_coordJoint (chanDistr W) j
  unfold mi
  rw [h1, h2]
  ring

end B0016

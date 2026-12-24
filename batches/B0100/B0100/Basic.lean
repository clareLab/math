module

public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace B0100

theorem smul_coe {G : Type*} [Group G] (H : Subgroup G) (b g : G) :
    b • (g : G ⧸ H) = ((b * g : G) : G ⧸ H) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul]

end B0100

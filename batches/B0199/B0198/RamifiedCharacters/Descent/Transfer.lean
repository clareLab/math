module

public import B0198.RamifiedCharacters.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.BigOperators

public section

namespace B0198.RamifiedCharacters

variable {G I M : Type} [Group G] [MulAction G I] [AddCommGroup M] [DistribMulAction G M]

theorem transition_mul (r : I → G) (g h : G) (i : I) :
    transition r (g * h) i = transition r g (h • i) * transition r h i := by
  simp [transition, mul_smul, mul_assoc]

theorem induced_mul {H : Subgroup G} {r : I → G} {z : G → M}
    (hr : ∀ g i, transition r g i ∈ H)
    (hz : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + g • z h) (g h : G) (i : I) :
    inducedCochain r z (g * h) i = inducedCochain r z g (h • i) +
      g • inducedCochain r z h i := by
  unfold inducedCochain
  have he : r (g • h • i) * transition r g (h • i) = g * r (h • i) := by
    simp [transition, ← mul_assoc]
  rw [transition_mul, hz _ (hr _ _) _ (hr _ _), mul_smul, smul_add,
    ← mul_smul (r (g • h • i)), he, mul_smul]

omit [DistribMulAction G M] in
theorem sum_action [Fintype I] (g : G) (f : I → M) : (∑ i, f (g • i)) = ∑ i, f i := by
  let e : I ≃ I :=
    { toFun := fun i => g • i
      invFun := fun i => g⁻¹ • i
      left_inv := fun i => inv_smul_smul g i
      right_inv := fun i => smul_inv_smul g i }
  exact e.sum_comp f

theorem transfer_crossed : Statements.Transfer := by
  intro G I M _ _ _ _ _ H r z hr hz
  constructor
  · intro g h
    simp only [transfer, induced_mul hr hz, Finset.sum_add_distrib, sum_action,
      Finset.smul_sum]
  · intro u i hu he
    unfold transfer
    rw [Finset.sum_eq_single i]
    · simp [inducedCochain, transition, hu]
    · intro j _ hj
      simp [inducedCochain, transition, hu, he j hj]
    · simp

end B0198.RamifiedCharacters

module

public import B0193.Statements.Main
import Mathlib.RingTheory.Ideal.Pointwise

public section

open scoped Pointwise

namespace B0193

theorem continuous_integral_action (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    [Algebra.IsIntegral K Ω] [TopologicalSpace (integralClosure ℤ Ω)]
    [DiscreteTopology (integralClosure ℤ Ω)] :
    ContinuousSMul (Ω ≃ₐ[K] Ω) (integralClosure ℤ Ω) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro x
  have he : MulAction.stabilizer (Ω ≃ₐ[K] Ω) x =
      MulAction.stabilizer (Ω ≃ₐ[K] Ω) (x : Ω) := by
    ext g
    exact Subtype.val_inj.symm
  rw [he]
  exact stabilizer_isOpen_of_isIntegral _

theorem absolute_inertia : Statements.AbsoluteInertia := by
  intro K Ω _ _ _ _ P hP
  let G := Ω ≃ₐ[K] Ω
  let A := integralClosure ℤ Ω
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  let : ContinuousSMul G A := continuous_integral_action K Ω
  have hc (x : A) (s : Set A) : IsClosed {g : G | g • x ∈ s} :=
    (isClosed_discrete s).preimage (continuous_id.smul continuous_const)
  refine ⟨?_, ?_, P.inertia_le_stabilizer, fun _ h => ⟨P, hP, Ideal.mem_inertia.mp h⟩⟩
  · have he : (P.inertia G : Set G) = ⋂ x : A, {g : G | g • x - x ∈ P} := by
      ext g
      rw [Set.mem_iInter]
      exact Ideal.mem_inertia
    rw [he]
    exact isClosed_iInter fun x => hc x {y | y - x ∈ P}
  · have he : (MulAction.stabilizer G P : Set G) =
        ⋂ x : A, {g : G | g • x ∈ P ↔ x ∈ P} := by
      ext g
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, ← Ideal.mem_inv_pointwise_smul_iff]
      constructor
      · intro h x
        rw [inv_smul_eq_iff.mpr h.symm]
      · intro h
        exact (inv_smul_eq_iff.mp (SetLike.ext h)).symm
    rw [he]
    exact isClosed_iInter fun x => hc x {y | y ∈ P ↔ x ∈ P}

end B0193

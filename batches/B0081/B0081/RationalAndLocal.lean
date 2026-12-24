module

public import B0081.Monic.Relation
public import B0081.Permutation.Determinant
public import B0081.Permutation.Rational
public import B0081.Burnside.Cyclic

@[expose] public noncomputable section

namespace B0081

universe u

open Polynomial

section Burnside

variable {G : Type u} [Group G] [Fintype G] {S T S' T' : Type u} [MulAction G S] [MulAction G T]
  [MulAction G S'] [MulAction G T'] [Fintype S] [Fintype T] [Fintype S'] [Fintype T']

omit [Fintype G] in
theorem mul_mem_integralDifferences_of_rat (h : IsomorphicPermutationModules ℚ G S T)
    (h' : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) G S' T') :
    (burnsideClass G S - burnsideClass G T) * (burnsideClass G S' - burnsideClass G T') ∈
      integralDifferences G := by
  classical
  exact mul_mem_integralDifferences (hasNonsingularIntertwiner_of_rat h) h'

theorem card_smul_mem_integralDifferences
    (h : ∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) G S T) :
    (Nat.card G : ℤ) • (burnsideClass G S - burnsideClass G T) ∈ integralDifferences G := by
  classical
  have : Fintype (negativeCosets G) := Fintype.ofFinite _
  have : Fintype (positiveCosets G) := Fintype.ofFinite _
  rw [← sub_mul_eq_card_smul _ fun g ↦ ?_]
  · exact mul_mem_integralDifferences (hasNonsingularIntertwiner_of_rat
      (isomorphicPermutationModules_of_card_fixedBy_eq card_fixedBy_negativeCosets)) h
  · rw [AddSubgroupClass.coe_sub, coe_burnsideClass, coe_burnsideClass, Pi.sub_apply,
      marks_zpowers, marks_zpowers,
      card_fixedBy_eq_of_isomorphicPermutationModules (PadicInt 2) (h 2) g, sub_self]

end Burnside

theorem rational_and_local_equivalence : Statements.RationalAndLocalEquivalence.{u} := by
  intro k D _ _ _ _ _ S T S' T' _ _ _ _ _ _ _ _ h h' u u'
  let := Fintype.ofFinite S
  let := Fintype.ofFinite T
  let := Fintype.ofFinite S'
  let := Fintype.ofFinite T'
  let := Fintype.ofFinite (D ≃ₐ[k] D)
  obtain ⟨Δ, hΔ, hv⟩ := exists_monic_forall_integralDifferences k D
  have h₁ := hv _ (mul_mem_integralDifferences_of_rat h h')
  have h₂ := hv _ (card_smul_mem_integralDifferences h')
  rw [map_mul, realization_sub, realization_sub] at h₁
  rw [map_zsmul, realization_sub, natCast_zsmul] at h₂
  exact ⟨⟨Δ, hΔ, h₁.1⟩, ⟨Δ, hΔ, h₂.1⟩, (completionMap_eq_zero_iff _).mpr h₁.2,
    (completionMap_eq_zero_iff _).mpr h₂.2⟩

end B0081

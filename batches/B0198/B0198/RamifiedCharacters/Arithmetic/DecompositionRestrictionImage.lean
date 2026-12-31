module

public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy
import Mathlib.FieldTheory.Galois.IsGaloisGroup

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise

theorem decomposition_restriction_image : Statements.DecompositionRestrictionImage := by
  intro F L _ _ _ _ _ p P pr lies H
  suffices single : ∀ (K : IntermediateField F L) [NumberField K] [IsGalois F K],
      let Q := P.under (𝓞 K)
      H.map (AlgEquiv.restrictNormalHom K) = MulAction.stabilizer Gal(K/F) Q ∧
        ((∀ g : Gal(K/F), g • Q = Q → g = 1) ↔ H ≤ K.fixingSubgroup) by
    refine ⟨single, ?_⟩
    intro I D _ _
    constructor
    · intro all
      rw [← le_fixedField_iff_le_fixingSubgroup]
      apply iSup_le
      intro i
      rw [le_fixedField_iff_le_fixingSubgroup]
      exact (single (D i)).2.mp (all i)
    intro le i
    exact (single (D i)).2.mpr (le.trans (fixingSubgroup_le (le_iSup D i)))
  intro K _ _ Q
  let π := AlgEquiv.restrictNormalHom (F := F) (K₁ := L) K
  have res (g : Gal(L/F)) : (g • P).under (𝓞 K) = π g • Q := by
    ext x
    rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
    have e : algebraMap (𝓞 K) (𝓞 L) (π g⁻¹ • x) =
        g⁻¹ • algebraMap (𝓞 K) (𝓞 L) x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply K g⁻¹ x.val)
    change _ ↔ algebraMap (𝓞 K) (𝓞 L) (π g⁻¹ • x) ∈ P
    rw [e]
  have image : H.map π = MulAction.stabilizer Gal(K/F) Q := by
    ext σ
    constructor
    · rintro ⟨g, hg, rfl⟩
      apply MulAction.mem_stabilizer_iff.mpr
      rw [← res, MulAction.mem_stabilizer_iff.mp hg]
    intro hσ
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
    have eq : (g • P).under (𝓞 K) = Q := (res g).trans (MulAction.mem_stabilizer_iff.mp hσ)
    have over : Q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P Q p.asIdeal
    let q : PrimeIdeal K := ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot Q⟩
    have : IsAlgClosure K L :=
      ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩
    obtain ⟨a, ha⟩ := absolute_prime_conjugacy K L q (g • P) P (pr.smul g)
      ⟨eq.symm⟩ pr ⟨rfl⟩
    let b := K.fixingSubgroupEquiv.symm a
    refine ⟨b.val * g, MulAction.mem_stabilizer_iff.mpr ?_, ?_⟩
    · rw [mul_smul]
      exact ha
    have eb : π b.val = 1 := by
      change b.val ∈ π.ker
      rw [show π.ker = K.fixingSubgroup from K.restrictNormalHom_ker]
      exact b.property
    rw [map_mul, eb, one_mul]
  refine ⟨image, ?_⟩
  rw [← K.restrictNormalHom_ker]
  constructor
  · intro split g hg
    apply split
    apply MulAction.mem_stabilizer_iff.mp
    rw [← image]
    exact ⟨g, hg, rfl⟩
  intro fixed σ hs
  have h := MulAction.mem_stabilizer_iff.mpr hs
  rw [← image] at h
  obtain ⟨g, hg, rfl⟩ := h
  exact fixed hg

end B0198.RamifiedCharacters

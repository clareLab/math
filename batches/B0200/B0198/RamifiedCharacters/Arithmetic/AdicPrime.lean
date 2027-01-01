module

public import B0198.RamifiedCharacters.Arithmetic.AbsolutePrimeConjugacy
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.Valuation.Integral

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero
open scoped Pointwise

theorem integral_norm_bound {M L : Type} [Field L] [NormedField M] [IsUltrametricDist M]
    (j : L →+* M) (x : 𝓞 L) : NormedField.valuation (j x.val) ≤ 1 := by
  let v : Valuation M NNReal := NormedField.valuation
  apply (Valuation.valuationSubring.integers v).isIntegral_iff_v_le_one.mp
  exact IsIntegral.map_of_comp_eq (algebraMap ℤ v.valuationSubring) j
    (Subsingleton.elim _ _) x.property

theorem prime_of_embedding {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    (p : PrimeIdeal F) {M : Type} [NormedField M] [IsUltrametricDist M] (j : L →+* M)
    (base : ∀ a : F, ‖j (algebraMap F L a)‖ = ‖algebraMap F (p.adicCompletion F) a‖) :
    ∃ Q : Ideal (𝓞 L), Q.IsPrime ∧ Q.LiesOver p.asIdeal ∧
      ∀ x : 𝓞 L, x ∈ Q ↔ ‖j x.val‖ < 1 := by
  let v : Valuation M NNReal := NormedField.valuation
  let f : 𝓞 L →+* v.valuationSubring :=
    (j.comp (algebraMap (𝓞 L) L)).codRestrict v.valuationSubring.toSubring
      (integral_norm_bound j)
  let Q := Ideal.comap f (IsLocalRing.maximalIdeal _)
  have mem (x : 𝓞 L) : x ∈ Q ↔ ‖j x.val‖ < 1 := by
    rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff]
    rfl
  refine ⟨Q, inferInstance, ?_, mem⟩
  constructor
  ext x
  rw [Ideal.mem_under, mem]
  change x ∈ p.asIdeal ↔ ‖j (algebraMap F L x.val)‖ < 1
  rw [base]
  exact (FinitePlace.norm_lt_one_iff_mem F p x).symm

theorem embedding_at_prime {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
    [IsAlgClosure F L] (p : PrimeIdeal F) (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver p.asIdeal] (M : Type) [Field M] [Algebra (p.adicCompletion F) M]
    [IsAlgClosure (p.adicCompletion F) M] [Algebra F M]
    [IsScalarTower F (p.adicCompletion F) M] :
    let K := p.adicCompletion F
    ∃ j : L →ₐ[F] M, ∀ x : 𝓞 L, x ∈ P ↔ spectralNorm K M (j x.val) < 1 := by
  intro K
  let : NontriviallyNormedField K := Valued.toNontriviallyNormedField K ℤᵐ⁰
  let : NormedField M := spectralNorm.normedField K M
  have : IsUltrametricDist M :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := K) (L := M))
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed K
  let i : L →ₐ[F] M := IsAlgClosed.lift
  have base (a : F) : ‖i (algebraMap F L a)‖ = ‖algebraMap F K a‖ := by
    rw [i.commutes, IsScalarTower.algebraMap_apply F K M]
    exact spectralNorm_extends _
  obtain ⟨Q, hq, lq, mem⟩ := prime_of_embedding p i.toRingHom base
  obtain ⟨σ, hσ⟩ := absolute_prime_conjugacy F L p P Q inferInstance inferInstance hq lq
  refine ⟨i.comp σ.toAlgHom, fun x => ?_⟩
  change x ∈ P ↔ ‖i.toRingHom (σ • x : 𝓞 L).val‖ < 1
  rw [← mem, ← hσ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]

end B0198.RamifiedCharacters

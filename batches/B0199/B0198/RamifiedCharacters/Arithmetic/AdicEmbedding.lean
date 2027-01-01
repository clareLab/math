module

public import B0198.RamifiedCharacters.Arithmetic.AdicPrime
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise

theorem continuous_galois_pullback {F L K M : Type} [Field F] [Field L] [Field K] [Field M]
    [Algebra F L] [Algebra K M] [IsAlgClosure K M]
    (j : L →+* M) (f : Gal(M/K) →* Gal(L/F))
    (act : ∀ g z, g (j z) = j (f g z)) : Continuous f := by
  apply continuous_of_continuousAt_one f
  rw [ContinuousAt, map_one]
  intro V hv
  obtain ⟨E, fin, sub⟩ := (krullTopology_mem_nhds_one_iff F L V).mp hv
  let b := Module.finBasis F E
  let W := ⋂ i, (MulAction.stabilizer Gal(M/K) (j (b i).val) : Set Gal(M/K))
  have op : IsOpen W := isOpen_iInter_of_finite fun _ => stabilizer_isOpen_of_isIntegral _
  have mem : (1 : Gal(M/K)) ∈ W := Set.mem_iInter.mpr fun _ => Subgroup.one_mem _
  rw [Filter.mem_map]
  filter_upwards [op.mem_nhds mem] with g hg
  apply sub
  have eq : (f g).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap := by
    apply b.ext
    intro i
    apply j.injective
    change j (f g (b i).val) = j (b i).val
    rw [← act]
    exact MulAction.mem_stabilizer_iff.mp (Set.mem_iInter.mp hg i)
  exact (mem_fixingSubgroup_iff E _).mpr fun x hx => LinearMap.congr_fun eq ⟨x, hx⟩

theorem adic_embedding : Statements.AdicEmbedding := by
  intro F L _ _ _ _ _ p P prime lies K D M _ _ _
  let : Algebra F M := ((algebraMap K M).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨j, mem⟩ := embedding_at_prime p P M
  let : Algebra L M := j.toRingHom.toAlgebra
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let f : Gal(M/K) →* Gal(L/F) :=
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom F)
  have act (g : Gal(M/K)) (z : L) : g (j z) = j (f g z) :=
    ((g.restrictScalars F).restrictNormal_commutes L z).symm
  have stab (g : Gal(M/K)) : f g ∈ D := by
    rw [MulAction.mem_stabilizer_iff]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, mem, mem]
    change spectralNorm K M (j (f g⁻¹ x.val)) < 1 ↔ spectralNorm K M (j x.val) < 1
    rw [← act, ← spectralNorm_eq_of_equiv]
  refine ⟨j.toRingHom, f.codRestrict D stab, fun a => j.commutes a, ?_, act⟩
  exact (continuous_galois_pullback j.toRingHom f act).subtype_mk stab

end B0198.RamifiedCharacters

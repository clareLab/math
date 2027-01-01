module

public import B0198.RamifiedCharacters.Defs
import Mathlib.FieldTheory.Galois.IsGaloisGroup

public section

namespace B0198.RamifiedCharacters

open NumberField IntermediateField B0198.Arithmetic
open scoped Pointwise

theorem conjugate_prime : Statements.ConjugatePrime := by
  intro F L _ _ _ _ _ K _ p q P hq prime lies
  let E := normalClosure F K L
  have le : K ≤ E := le_normalClosure K
  have : NumberField E := NumberField.of_module_finite F E
  let : Algebra K E := (inclusion le).toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Q, hQ, hQq⟩ := (inferInstance : Nonempty (q.asIdeal.primesOver (𝓞 E)))
  have hQp := Ideal.LiesOver.trans Q q.asIdeal p.asIdeal
  let W := P.under (𝓞 E)
  have hw : W.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P W p.asIdeal
  obtain ⟨σ, hσ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup p.asIdeal W Q Gal(E/F)
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
  refine ⟨g, ?_⟩
  have hg : (g • P).LiesOver Q := by
    constructor
    rw [← hσ]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under, Ideal.mem_under,
      Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
    have he : algebraMap (𝓞 E) (𝓞 L) (AlgEquiv.restrictNormalHom E g⁻¹ • x) =
        g⁻¹ • algebraMap (𝓞 E) (𝓞 L) x :=
      RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply E g⁻¹ x.val)
    rw [he]
  exact Ideal.LiesOver.trans (g • P) Q q.asIdeal

end B0198.RamifiedCharacters

module

public import B0198.RamifiedCharacters.Defs
import Mathlib.FieldTheory.Galois.IsGaloisGroup

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField IntermediateField
open scoped Pointwise

theorem decomposition_restriction : Statements.DecompositionRestriction := by
  intro F L _ _ _ _ _ K E _ _ _ i q P prime lies dec g
  let : Algebra K E := (inclusion i).toAlgebra
  have : IsScalarTower F K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois K E := IsGalois.tower_top_of_isGalois F K E
  let Q := P.under (𝓞 E)
  let σ := AlgEquiv.restrictNormalHom E g⁻¹
  constructor
  · intro hg
    have hQ : Q.LiesOver q.asIdeal := Ideal.LiesOver.tower_bot P Q q.asIdeal
    have hw : (g⁻¹ • P).LiesOver (σ • Q) := by
      constructor
      ext x
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_under, Ideal.mem_under,
        Ideal.mem_pointwise_smul_iff_inv_smul_mem]
      have he : algebraMap (𝓞 E) (𝓞 L) (σ⁻¹ • x) =
          (g⁻¹)⁻¹ • algebraMap (𝓞 E) (𝓞 L) x := by
        unfold σ
        rw [← map_inv]
        exact RingOfIntegers.ext (AlgEquiv.restrictNormalHom_apply E _ x.val)
      rw [he]
    have hq : (σ • Q).LiesOver q.asIdeal :=
      Ideal.LiesOver.tower_bot (g⁻¹ • P) (σ • Q) q.asIdeal
    have hpr : (σ • Q).IsPrime := (inferInstance : Q.IsPrime).smul _
    obtain ⟨h, eh⟩ := Ideal.exists_smul_eq_of_isGaloisGroup q.asIdeal (σ • Q) Q Gal(E/K)
    have stab : (h.restrictScalars F * σ) • Q = Q := by
      rw [mul_smul]
      exact eh
    apply K.fixingSubgroup.inv_mem_iff.mp
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let y : K := ⟨x, hx⟩
    have fixed : σ (inclusion i y) = inclusion i y := by
      apply h.injective
      exact (dec _ stab y).trans (h.commutes y).symm
    exact (AlgEquiv.restrictNormalHom_apply E g⁻¹ (inclusion i y)).symm.trans
      (congrArg Subtype.val fixed)
  intro hg
  constructor
  ext x
  rw [Ideal.mem_under, Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  have e : g • algebraMap (𝓞 K) (𝓞 L) x = algebraMap (𝓞 K) (𝓞 L) x :=
    RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff K g).mp hg _ x.val.property)
  rw [e]
  exact Ideal.mem_of_liesOver P q.asIdeal x

end B0198.RamifiedCharacters

module

public import B0193.Arithmetic.ArtinNormSurjectivity
public import B0193.Arithmetic.AxisFixedField
public import B0193.Arithmetic.OrdinaryConjugation
import Mathlib.FieldTheory.Galois.Infinite

public section

open NumberField

namespace B0193

theorem axis_norm_growth : Statements.AxisNormGrowth := by
  intro p hp K Ω _ _ _ _ _ D _ _ _ _ q cq n hi j hj E L
  obtain ⟨P, hP, hI⟩ := hi
  obtain ⟨he, fe, _⟩ := axis_fixed_field p K Ω D q cq n
  obtain ⟨hl, fl, _⟩ := axis_fixed_field p K Ω D q cq j
  have hsub : axisSubgroup q j ≤ axisSubgroup q n := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rintro g ⟨x, hx⟩
    refine ⟨.ofAdd ((p : PadicInt p) ^ i * x.toAdd), ?_⟩
    rw [← hx]
    simp [axisHom, pow_add, mul_assoc]
  have h : E ≤ L := by
    apply (IntermediateField.le_fixedField_iff_le_fixingSubgroup _ E).mpr
    rw [he]
    exact hsub
  refine ⟨h, fe, fl, ?_⟩
  let : NumberField E := NumberField.of_module_finite K E
  let : NumberField L := NumberField.of_module_finite K L
  let : Algebra E L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  let : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsAlgClosure E Ω :=
    ⟨IsAlgClosure.isAlgClosed K, ⟨fun x =>
      IsAlgebraic.tower_top E (Algebra.IsAlgebraic.isAlgebraic x : IsAlgebraic K x)⟩⟩
  apply (artin_norm_surjectivity p E L Ω).2.2.mpr
  intro g
  let x := E.fixingSubgroupEquiv.symm g
  have hx : x.val ∈ axisSubgroup q n := he ▸ x.property
  obtain ⟨t, ht, et⟩ := hI (show q x.val ∈ (axisHom p D n).range from hx)
  have hy : x.val * t⁻¹ ∈ L.fixingSubgroup := by
    rw [hl]
    change q (x.val * t⁻¹) ∈ (axisHom p D j).range
    rw [map_mul, map_inv, et, mul_inv_cancel]
    exact Subgroup.one_mem _
  let y := L.fixingSubgroupEquiv ⟨x.val * t⁻¹, hy⟩
  refine ⟨y, (abelian_pro_p_quotient p _ (ordinaryRelations E Ω)).2.1 ?_⟩
  have ht' : t ∈ E.fixingSubgroup := by
    rw [he]
    change q t ∈ (axisHom p D n).range
    rw [et]
    exact hx
  let z := E.fixingSubgroupEquiv ⟨t, ht'⟩
  have hz : y.restrictScalars E = g * z⁻¹ := rfl
  have hrel : z ∈ ordinaryRelations E Ω :=
    .inl ⟨P, hP, fun a => Ideal.mem_inertia.mp ht a⟩
  rw [hz, mul_inv_rev, inv_inv, ← mul_assoc]
  exact ordinary_conjugation E Ω z g hrel

end B0193

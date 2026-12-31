module

public import B0198.RamifiedCharacters.Defs
public import Mathlib.FieldTheory.PurelyInseparable.Basic

public section

namespace B0198.RamifiedCharacters

open IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem restriction_injective [Normal K L] :
    Function.Injective (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) (separableClosure K L)) := by
  intro g h e
  have he : g.toRingEquiv.toRingHom = h.toRingEquiv.toRingHom := by
    apply IsPurelyInseparable.injective_comp_algebraMap (separableClosure K L) L L
    ext x
    change g x.val = h x.val
    rw [← AlgEquiv.restrictNormalHom_apply (separableClosure K L) g x, e,
      AlgEquiv.restrictNormalHom_apply]
  exact AlgEquiv.ext fun x => DFunLike.congr_fun he x

theorem binary_eq (a b : Binary) : a = b ↔ (a = 0 ↔ b = 0) := by
  exact (by decide : ∀ x y : Binary, x = y ↔ (x = 0 ↔ y = 0)) a b

variable [TopologicalSpace Binary] [DiscreteTopology Binary]

set_option linter.concreteInstances false in
theorem quadratic_generator [Normal K L] (h2 : (2 : K) ≠ 0) (χ : QuadraticCharacter K L) :
    ∃ a : Kˣ, ∃ z : L, z ^ 2 = algebraMap K L a.val ∧
      ∀ g : Gal(L/K), g z = z ↔ χ.val g = 0 := by
  classical
  have add := χ.property.2.1
  have he : χ.val 1 = 0 := by simpa using (add 1 1).symm
  have inv (g : Gal(L/K)) : χ.val g⁻¹ = -χ.val g := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add, inv_mul_cancel, he]
  let H : Subgroup Gal(L/K) :=
    { carrier := {g | χ.val g = 0}
      one_mem' := he
      mul_mem' := fun {x y} hx hy => (add x y).trans (by rw [show χ.val x = 0 from hx,
        show χ.val y = 0 from hy, add_zero])
      inv_mem' := fun {x} hx => (inv x).trans (by rw [show χ.val x = 0 from hx, neg_zero]) }
  by_cases ht : ∀ g, χ.val g = 0
  · exact ⟨1, 1, by simp, fun g => by simp [ht]⟩
  push Not at ht
  obtain ⟨τ, nt⟩ := ht
  have op : IsOpen (H : Set Gal(L/K)) :=
    χ.property.1.isOpen_preimage {0} (isOpen_discrete _)
  obtain ⟨E, hE, hN, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L _).mp
    (op.mem_nhds H.one_mem)
  let M := separableClosure K E
  let π : Gal(L/K) →* Gal(M/K) :=
    (AlgEquiv.restrictNormalHom M).comp (AlgEquiv.restrictNormalHom E)
  have sur : Function.Surjective π :=
    (AlgEquiv.restrictNormalHom_surjective E).comp (AlgEquiv.restrictNormalHom_surjective L)
  let J := H.map π
  have mem (g : Gal(L/K)) : π g ∈ J ↔ χ.val g = 0 := by
    refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
    rintro ⟨u, hu, eu⟩
    have e : AlgEquiv.restrictNormalHom E u = AlgEquiv.restrictNormalHom E g :=
      restriction_injective (K := K) (L := E) eu
    have w : u⁻¹ * g ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
    change g ∈ H
    simpa using H.mul_mem hu (sub w)
  have hm : π τ ∉ (fixedField J).fixingSubgroup := by
    rw [fixingSubgroup_fixedField, mem]
    exact nt
  rw [IntermediateField.mem_fixingSubgroup_iff] at hm
  push Not at hm
  obtain ⟨y, hy, ne⟩ := hm
  have eq (g h : Gal(L/K)) (e : χ.val g = χ.val h) : π g y = π h y := by
    have hmem : π (h⁻¹ * g) ∈ J := (mem _).mpr (by rw [add, inv, e, neg_add_cancel])
    rw [map_mul, map_inv] at hmem
    simpa using congrArg (fun x => π h x) ((mem_fixedField_iff J y).mp hy _ hmem)
  let z := y - π τ y
  have nz : z ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have act (g : Gal(L/K)) :
      (π g z = z ↔ χ.val g = 0) ∧ π g z ^ 2 = z ^ 2 := by
    have aux (a b : Binary) (ha : a ≠ 0) (hb : b ≠ 0) : a + b = 0 :=
      (by decide : ∀ x y : Binary, x ≠ 0 → y ≠ 0 → x + y = 0) a b ha hb
    dsimp only [z]
    rw [map_sub, ← AlgEquiv.mul_apply, ← map_mul]
    by_cases h : χ.val g = 0
    · rw [eq g 1 (h.trans he.symm), eq (g * τ) τ (by rw [add, h, zero_add])]
      simp [h]
    · have h' := (binary_eq _ _).mpr (iff_of_false h nt)
      rw [eq g τ h', eq (g * τ) 1 (by rw [add, aux _ _ h nt, he]), map_one,
        AlgEquiv.one_apply,
        ← neg_sub, neg_sq]
      have ne' : -(y - π τ y) ≠ y - π τ y := by
        intro e
        have hm : (2 : M) ≠ 0 := by
          simpa only [map_ofNat] using (map_ne_zero (algebraMap K M)).mpr h2
        exact (mul_ne_zero hm nz) (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact e)
      exact ⟨iff_of_false ne' h, rfl⟩
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (z ^ 2)).mpr
    (fun f => by obtain ⟨g, rfl⟩ := sur f; rw [map_pow, (act g).2])
  have na : a ≠ 0 := fun h => (pow_ne_zero 2 nz) (by rw [← ha, h, map_zero])
  refine ⟨Units.mk0 a na, z.val.val, ?_, ?_⟩
  · exact congrArg (fun x : M => x.val.val) ha.symm
  intro g
  rw [← (act g).1]
  change g z.val.val = z.val.val ↔
    AlgEquiv.restrictNormalHom M (AlgEquiv.restrictNormalHom E g) z = z
  rw [← Subtype.val_inj, AlgEquiv.restrictNormalHom_apply, ← Subtype.val_inj,
    AlgEquiv.restrictNormalHom_apply]

end B0198.RamifiedCharacters

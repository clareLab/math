module

public import B0198.RamifiedCharacters.Arithmetic.QuadraticGenerator
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open IntermediateField

theorem subgroup_quadratic_character : Statements.SubgroupQuadraticCharacter := by
  classical
  intro F L _ _ _ _ _ _ _ H χ
  have add := χ.property.2.1
  have zero : χ.val 1 = 0 := by simpa using (add 1 1).symm
  have inv (g : H) : χ.val g⁻¹ = -χ.val g := by
    apply eq_neg_of_add_eq_zero_left
    rw [← add, inv_mul_cancel, zero]
  by_cases triv : ∀ g, χ.val g = 0
  · exact ⟨1, one_ne_zero, fun g => by simp [triv]⟩
  push Not at triv
  obtain ⟨τ, nt⟩ := triv
  let B : Subgroup H :=
    { carrier := {g | χ.val g = 0}
      one_mem' := zero
      mul_mem' := fun {x y} hx hy => (add x y).trans
        (by rw [show χ.val x = 0 from hx, show χ.val y = 0 from hy, add_zero])
      inv_mem' := fun {x} hx => (inv x).trans (by rw [show χ.val x = 0 from hx, neg_zero]) }
  have op : IsOpen (B : Set H) := χ.property.1.isOpen_preimage {0} (isOpen_discrete _)
  obtain ⟨U, ou, pre⟩ := isOpen_induced_iff.mp op
  have one : (1 : Gal(L/F)) ∈ U := by
    change (1 : H) ∈ Subtype.val ⁻¹' U
    rw [pre]
    exact B.one_mem
  obtain ⟨E, fin, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal F L U).mp
    (ou.mem_nhds one)
  let π := (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) E).comp H.subtype
  let J := B.map π
  have mem (g : H) : π g ∈ J ↔ χ.val g = 0 := by
    refine ⟨?_, fun h => ⟨g, h, rfl⟩⟩
    rintro ⟨u, hu, eq⟩
    have w : (u⁻¹ * g : H).val ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker, MonoidHom.mem_ker]
      change π (u⁻¹ * g) = 1
      rw [map_mul, map_inv, eq, inv_mul_cancel]
    have h : u⁻¹ * g ∈ (B : Set H) := by
      rw [← pre]
      exact sub w
    change g ∈ B
    simpa using B.mul_mem hu h
  have hm : π τ ∉ (fixedField J).fixingSubgroup := by
    rw [fixingSubgroup_fixedField, mem]
    exact nt
  rw [IntermediateField.mem_fixingSubgroup_iff] at hm
  push Not at hm
  obtain ⟨x, hx, ne⟩ := hm
  have eq (g h : H) (e : χ.val g = χ.val h) : π g x = π h x := by
    have v := (mem (h⁻¹ * g)).mpr (by rw [add, inv, e, neg_add_cancel])
    rw [map_mul, map_inv] at v
    simpa using congrArg (fun y => π h y) ((mem_fixedField_iff J x).mp hx _ v)
  let y := x - π τ x
  have ny : y ≠ 0 := sub_ne_zero.mpr (Ne.symm ne)
  have nz : y.val ≠ 0 := fun h => ny (Subtype.ext h)
  refine ⟨y.val, nz, ?_⟩
  intro g
  have act : g.val y.val = (π g y).val :=
    (AlgEquiv.restrictNormalHom_apply E g.val y).symm
  rw [map_pow, act]
  have subeq : π g y = π g x - π (g * τ) x := by
    rw [map_mul, AlgEquiv.mul_apply]
    exact map_sub ..
  by_cases h : χ.val g = 0
  · have hy : π g y = y := by
      rw [subeq, eq g 1 (h.trans zero.symm), eq (g * τ) τ (by rw [add, h, zero_add])]
      simp [y]
    simp [hy, h]
  have sum : χ.val g + χ.val τ = 0 := by
    rw [(binary_eq _ _).mpr (iff_of_false h nt)]
    exact (by decide : ∀ b : Binary, b + b = 0) _
  have hy : π g y = -y := by
    rw [subeq, eq g τ ((binary_eq _ _).mpr (iff_of_false h nt)),
      eq (g * τ) 1 (by rw [add, sum, zero]), map_one, AlgEquiv.one_apply, ← neg_sub]
  rw [hy]
  change (-y.val) ^ 2 = _ ∧ (-y.val = y.val ↔ _)
  refine ⟨neg_sq _, iff_of_false ?_ h⟩
  intro he
  have two : (2 : L) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap F L)).mpr (show (2 : F) ≠ 0 by norm_num)
  exact (mul_ne_zero two nz)
    (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact he)

end B0198.RamifiedCharacters

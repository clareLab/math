module

public import B0198.RamifiedCharacters.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

theorem subgroup_hilbert_ninety : Statements.SubgroupHilbertNinety := by
  classical
  intro K L _ _ _ _ H f hc hf
  have one : f 1 = 1 := by simpa using (hf 1 1).symm
  obtain ⟨U, ou, pre⟩ := isOpen_induced_iff.mp (hc.isOpen_fiber 1)
  have mem : (1 : Gal(L/K)) ∈ U := by
    change (1 : H) ∈ Subtype.val ⁻¹' U
    rw [pre]
    exact one
  obtain ⟨E, fin, nor, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L U).mp
    (ou.mem_nhds mem)
  let π := (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) E).comp H.subtype
  choose s hs using π.rangeRestrict_surjective
  have desc (g h : H) (e : π.rangeRestrict g = π.rangeRestrict h) : f g = f h := by
    have hh : (h⁻¹ * g : H).val ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker]
      change π (h⁻¹ * g) = 1
      rw [map_mul, map_inv, show π g = π h from congrArg Subtype.val e, inv_mul_cancel]
    have fk : h⁻¹ * g ∈ Subtype.val ⁻¹' U := sub hh
    rw [pre] at fk
    change f (h⁻¹ * g) = 1 at fk
    simpa [fk] using hf h (h⁻¹ * g)
  let a (σ : π.range) : E →* L :=
    (algebraMap E L).toMonoidHom.comp σ.val.toAlgHom.toRingHom.toMonoidHom
  have inj : Function.Injective a := by
    intro σ τ e
    apply Subtype.ext
    ext x
    exact congrArg (fun u : E →* L => u x) e
  have li := (linearIndependent_monoidHom E L).comp a inj
  let T (x : E) := ∑ σ : π.range, (f (s σ) : L) * a σ x
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    apply (f (s 1)).ne_zero
    apply Fintype.linearIndependent_iff.mp li (fun σ => (f (s σ) : L)) _ 1
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h x
  refine ⟨Units.mk0 (T x) hx, fun g => eq_div_iff_mul_eq'.mpr (Units.ext ?_)⟩
  change (f g : L) * g.val (T x) = T x
  unfold T
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective (fun σ => π.rangeRestrict g * σ)
    (Group.mulLeft_bijective _) _ _ ?_
  intro σ
  have e : f (s (π.rangeRestrict g * σ)) = f g * (g.val • f (s σ)) := by
    rw [← hf]
    apply desc
    rw [hs, map_mul, hs]
  have ha : a (π.rangeRestrict g * σ) x = g.val (a σ x) :=
    AlgEquiv.restrictNormalHom_apply E g.val (σ.val x)
  rw [map_mul, ← mul_assoc, e, ha]
  rfl

end B0198.RamifiedCharacters

module

public import B0198.Cohomology.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

namespace B0198.Cohomology

open scoped Topology

@[expose] def FirstVanishing (X : DiscreteModule) (H : Subgroup X.G) :=
  ∀ f : H → X.A, IsLocallyConstant f →
    (∀ g h : H, f (g * h) = f g + (g : X.G) • f h) →
    ∃ u : X.A, ∀ g : H, f g = u - (g : X.G) • u

theorem subgroupHilbertNinety {K L : Type} [Field K] [Field L] [Algebra K L] [Normal K L]
    (H : Subgroup Gal(L/K)) (ho : IsOpen (H : Set Gal(L/K))) :
    FirstVanishing (unitsModule K L) H := by
  classical
  intro b hb db
  let f : H → Lˣ := fun g => (b g).toMul
  have hc : IsLocallyConstant f := hb.comp Additive.toMul
  have hf (g h : H) : f (g * h) = f g * ((g : Gal(L/K)) • f h) :=
    congrArg Additive.toMul (db g h)
  have h1 : f 1 = 1 := by simpa using (hf 1 1).symm
  let U := Subtype.val '' {g : H | f g = 1}
  have hu : U ∈ 𝓝 (1 : Gal(L/K)) :=
    (ho.isOpenMap_subtype_val _ (hc.isOpen_fiber 1)).mem_nhds ⟨1, h1, rfl⟩
  obtain ⟨E, hE, hN, hfix⟩ := (krullTopology_mem_nhds_one_iff_of_normal K L U).mp hu
  let π : H →* Gal(E/K) := (AlgEquiv.restrictNormalHom E).comp H.subtype
  choose s hs using π.rangeRestrict_surjective
  have he (g h : H) (e : π.rangeRestrict g = π.rangeRestrict h) : f g = f h := by
    have hh : (↑(h⁻¹ * g) : Gal(L/K)) ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker]
      change π (h⁻¹ * g) = 1
      rw [map_mul, map_inv, show π g = π h from congrArg Subtype.val e, inv_mul_cancel]
    obtain ⟨k, hk, ek⟩ := hfix hh
    have fk : f (h⁻¹ * g) = 1 := (congrArg f (Subtype.ext ek)).symm.trans hk
    simpa [fk] using hf h (h⁻¹ * g)
  let a (σ : π.range) : E →* L :=
    (algebraMap E L).toMonoidHom.comp σ.val.toAlgHom.toRingHom.toMonoidHom
  have hi : Function.Injective a := by
    intro σ τ e
    apply Subtype.ext
    ext x
    exact congrArg (fun u : E →* L => u x) e
  have hli := (linearIndependent_monoidHom E L).comp a hi
  let T (x : E) := ∑ σ : π.range, (f (s σ) : L) * a σ x
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    apply (f (s 1)).ne_zero
    apply Fintype.linearIndependent_iff.mp hli (fun σ => (f (s σ) : L)) _ 1
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h x
  let u := Units.mk0 (T x) hx
  refine ⟨Additive.ofMul u, fun (g : H) => ?_⟩
  change f g = u / (g.val • u)
  apply eq_div_iff_mul_eq'.mpr
  apply Units.ext
  change (f g : L) * g.val (T x) = T x
  unfold T
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective (fun σ => π.rangeRestrict g * σ)
    (Group.mulLeft_bijective _) _ _ ?_
  intro σ
  have e : f (s (π.rangeRestrict g * σ)) = f g * (g.val • f (s σ)) := by
    rw [← hf]
    apply he
    rw [hs, map_mul, hs]
  rw [map_mul, ← mul_assoc, e]
  have ha : a (π.rangeRestrict g * σ) x = g.val (a σ x) :=
    AlgEquiv.restrictNormalHom_apply E g.val (σ.val x)
  rw [ha]
  rfl

end B0198.Cohomology

module

public import B0198.Cohomology.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

namespace B0198.Cohomology

open scoped Topology
open Filter

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem hilbertNinety : Statements.HilbertNinety := by
  classical
  intro K L _ _ _ _ f hc hf
  have h1 : f 1 = 1 := by simpa using (hf 1 1).symm
  obtain ⟨E, hE, hN, hfix⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K L {g | f g = 1}).mp
      ((hc.isOpen_fiber 1).mem_nhds h1)
  let π : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  choose s hs using (show Function.Surjective π from
    AlgEquiv.restrictNormalHom_surjective L)
  have he (g h : Gal(L/K)) (e : π g = π h) : f g = f h := by
    have hh : h⁻¹ * g ∈ E.fixingSubgroup := by
      rw [← E.restrictNormalHom_ker]
      change π (h⁻¹ * g) = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    simpa [show f (h⁻¹ * g) = 1 from hfix hh] using hf h (h⁻¹ * g)
  let a (σ : Gal(E/K)) : E →* L :=
    (algebraMap E L).toMonoidHom.comp σ.toAlgHom.toRingHom.toMonoidHom
  have hi : Function.Injective a := by
    intro σ τ e
    ext x
    exact congrArg (fun u : E →* L => u x) e
  have hli := (linearIndependent_monoidHom E L).comp a hi
  let T (x : E) := ∑ σ : Gal(E/K), (f (s σ) : L) * a σ x
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := by
    by_contra! h
    apply (f (s 1)).ne_zero
    apply Fintype.linearIndependent_iff.mp hli (fun σ => (f (s σ) : L)) _ 1
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact h x
  refine ⟨Units.mk0 (T x) hx, fun g => ?_⟩
  apply eq_div_iff_mul_eq'.mpr
  apply Units.ext
  change (f g : L) * g (T x) = T x
  unfold T
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_bijective (fun σ => π g * σ) (Group.mulLeft_bijective _) _ _ ?_
  intro σ
  have e : f (s (π g * σ)) = f g * (g • f (s σ)) := by
    rw [← hf]
    apply he
    rw [hs, map_mul, hs]
  rw [map_mul, ← mul_assoc, e]
  have ha : a (π g * σ) x = g (a σ x) :=
    AlgEquiv.restrictNormalHom_apply E g (σ x)
  rw [ha]
  rfl

end B0198.Cohomology

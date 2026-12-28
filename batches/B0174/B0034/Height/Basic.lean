module

public import B0034.Height.CauchyBinet
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

namespace B0034

open Finset Matrix B0034.Statements NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem prod_norm_embeddings (x : K) :
    ∏ σ : K →+* ℂ, ‖σ x‖ = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  classical
  have h := congrArg Norm.norm (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  rw [norm_prod, ← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => ‖f x‖)
      (fun φ => ‖φ x‖) fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← h, eq_ratCast, Complex.norm_ratCast]

theorem sum_log_embeddings (x : K) (hx : x ≠ 0) :
    ∑ σ : K →+* ℂ, Real.log ‖σ x‖ = Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  rw [← prod_norm_embeddings, Real.log_prod]
  intro σ _
  exact norm_ne_zero_iff.mpr ((map_ne_zero σ).mpr hx)

theorem finsum_log_finitePlace (x : K) (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace K, Real.log (v x) = - Real.log |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have hfin : (Function.mulSupport fun v : FinitePlace K => v x).Finite :=
    FinitePlace.hasFiniteMulSupport hx
  have hsub1 : Function.mulSupport (fun v : FinitePlace K => v x) ⊆ ↑hfin.toFinset :=
    fun v hv => (Set.Finite.mem_toFinset hfin).mpr hv
  have hsub2 : Function.support (fun v : FinitePlace K => Real.log (v x)) ⊆ ↑hfin.toFinset := by
    intro v hv
    refine (Set.Finite.mem_toFinset hfin).mpr ?_
    show v x ≠ 1
    intro h1
    exact hv (by show Real.log (v x) = 0; rw [h1, Real.log_one])
  rw [finsum_eq_sum_of_support_subset _ hsub2, ← Real.log_prod,
    ← finprod_eq_prod_of_mulSupport_subset _ hsub1, FinitePlace.prod_eq_inv_abs_norm hx]
  · push_cast
    rw [Real.log_inv]
  · intro v _
    exact (FinitePlace.pos_iff.mpr hx).ne'

theorem sum_log_embeddings_add_finsum_log (x : K) (hx : x ≠ 0) :
    ∑ σ : K →+* ℂ, Real.log ‖σ x‖ + ∑ᶠ v : FinitePlace K, Real.log (v x) = 0 := by
  rw [sum_log_embeddings x hx, finsum_log_finitePlace x hx, add_neg_cancel]

end B0034

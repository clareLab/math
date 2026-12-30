module

public import B0194.Rank.MarkedLowerBound
public import B0194.Rank.FellAbsorption
public import B0194.Rank.FiniteGroup
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public noncomputable section

namespace B0194

open Matrix
open scoped InnerProductSpace

variable {α : Type*} [Fintype α] [DecidableEq α]

def finiteOperator (A : Matrix α α ℂ) : L2 α →ₗ[ℂ] L2 α :=
  l2Equiv.symm.conj A.toLin'

theorem finiteOperator_rank (A : Matrix α α ℂ) :
    Module.finrank ℂ (LinearMap.range (finiteOperator A)) = A.rank := by
  rw [Matrix.rank, ← toLin'_apply']
  refine LinearEquiv.finrank_eq (l2Equiv.ofSubmodules _ _ ?_)
  rw [← LinearMap.range_comp]
  have he : l2Equiv.toLinearMap ∘ₗ finiteOperator A = A.toLin' ∘ₗ l2Equiv.toLinearMap := rfl
  rw [he, LinearMap.range_comp_of_range_eq_top _ l2Equiv.range]

theorem norm_trace_le_rank (A : Matrix α α ℂ) (C : ℝ)
    (h : ∀ v, ‖finiteOperator A v‖ ≤ C * ‖v‖) : ‖A.trace‖ ≤ C * A.rank := by
  let T := finiteOperator A
  let K := LinearMap.range T
  let b := stdOrthonormalBasis ℂ K
  have he : A.trace = LinearMap.trace ℂ K (T.rangeRestrict ∘ₗ K.subtype) := by
    rw [← LinearMap.trace_comp_comm', ← A.trace_toLin'_eq]
    exact (LinearMap.trace_conj' A.toLin' l2Equiv.symm).symm
  rw [he, LinearMap.trace_eq_sum_inner _ b, ← finiteOperator_rank]
  refine (norm_sum_le _ _).trans ?_
  have hb (j) : ‖⟪b j, (T.rangeRestrict ∘ₗ K.subtype) (b j)⟫_ℂ‖ ≤ C := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 j, one_mul]
    change ‖finiteOperator A (b j : L2 α)‖ ≤ C
    simpa only [Submodule.norm_coe, b.orthonormal.1 j, mul_one] using h (b j)
  refine (Finset.sum_le_sum fun j _ => hb j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem trace_rank_bound (A : Matrix α α ℂ) :
    2 * A.trace.re - (Aᴴ * A).trace.re ≤ A.rank := by
  let K := LinearMap.range (finiteOperator A)
  let v (i : α) : L2 α := lp.single 2 i 1
  let y (i : α) := finiteOperator A (v i)
  have hy (i j : α) : (y i : α → ℂ) j = A j i := by
    change (A *ᵥ (fun l => (v i : α → ℂ) l)) j = _
    simp [v, mulVec, dotProduct, lp.single_apply, Pi.single_apply]
  have hp (i : α) : projectionForm (v i) (y i) =
      2 * (A i i).re - ((Aᴴ * A) i i).re := by
    have hn : ‖y i‖ ^ 2 = ((Aᴴ * A) i i).re := by
      rw [norm_sq_eq_sum, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hy, conjTranspose_apply, Complex.star_def, Complex.conj_mul']
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [projectionForm, hn, show v i = lp.single 2 i 1 from rfl, lp.inner_single_left, hy,
      RCLike.inner_apply, map_one, mul_one]
    rfl
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    projectionForm_le K (v i) (y i) (show y i ∈ K from ⟨_, rfl⟩)
  simp only [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, v, sum_norm_sq_starProjection,
    K, finiteOperator_rank] at hs
  simpa only [Matrix.trace, diag_apply, Complex.re_sum] using hs

variable {d : ℕ}

theorem finiteOperator_unitary (U : Mat ℂ d d) (hu : U ∈ unitaryGroup (Fin d) ℂ)
    (v : L2 (Fin d)) : ‖finiteOperator U v‖ = ‖v‖ := by
  have he : ‖finiteOperator U v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq_sum, norm_sq_eq_sum]
    exact sum_norm_sq_mulVec U hu v
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem unitary_trace_sub_le (U V : Mat ℂ d d) (hu : U ∈ unitaryGroup (Fin d) ℂ)
    (hv : V ∈ unitaryGroup (Fin d) ℂ) :
    ‖U.trace - V.trace‖ ≤ 2 * (U - V).rank := by
  rw [← trace_sub]
  refine norm_trace_le_rank _ _ fun v => ?_
  have he : finiteOperator (U - V) v = finiteOperator U v - finiteOperator V v := by
    simp [finiteOperator, LinearEquiv.conj_apply]
  rw [he, two_mul]
  exact (norm_sub_le _ _).trans_eq (by
    rw [finiteOperator_unitary U hu, finiteOperator_unitary V hv])

end B0194

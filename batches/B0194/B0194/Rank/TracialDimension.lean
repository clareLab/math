module

public import B0194.Rank.TracialTrace

@[expose] public noncomputable section

namespace B0194.TracialRepresentation

open Filter Topology ContinuousLinearMap MonoidAlgebra
open scoped InnerProductSpace InnerProduct Classical

variable {F : Type*} [Group F] {X : TracialRepresentation F} {m n k s t : ℕ}

def dim (V : Submodule ℂ (X.Space n)) : ℝ :=
  ∑ i, ‖V.topologicalClosure.starProjection (PiLp.single 2 i X.ξ)‖ ^ 2

theorem dim_mono {V W : Submodule ℂ (X.Space n)} (h : V ≤ W) : dim V ≤ dim W :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_starProjection_le_of_le (Submodule.topologicalClosure_mono h) _) _

theorem dim_sup {V W : Submodule ℂ (X.Space n)} (h : V ≤ Wᗮ) :
    dim (V ⊔ W) = dim V + dim W := by
  unfold dim
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => norm_sq_starProjection_closure_sup h _

theorem dim_closure (V : Submodule ℂ (X.Space n)) : dim V.topologicalClosure = dim V := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [starProjection_eq_of_eq (V.isClosed_topologicalClosure.submodule_topologicalClosure_eq)]

theorem dim_orthogonal (V : Submodule ℂ (X.Space n)) : dim V + dim Vᗮ = n := by
  have he (i : Fin n) : ‖V.topologicalClosure.starProjection (PiLp.single 2 i X.ξ)‖ ^ 2 +
      ‖Vᗮ.topologicalClosure.starProjection (PiLp.single 2 i X.ξ)‖ ^ 2 = 1 := by
    have hh : Vᗮ.topologicalClosure = V.topologicalClosureᗮ := by
      rw [orthogonal_topologicalClosure, V.isClosed_orthogonal.submodule_topologicalClosure_eq]
    rw [starProjection_eq_of_eq hh, ← Submodule.norm_sq_eq_add_norm_sq_starProjection,
      PiLp.norm_single, X.unit, one_pow]
  unfold dim
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => he i]
  simp

def resolventProduct (T : X.Space n →L[ℂ] X.Space m) (l : ℕ) :
    X.Space n →L[ℂ] X.Space n :=
  (T†).comp (T.comp ((gramEquiv T (Nat.one_div_pos_of_nat (n := l))).symm :
    X.Space n →L[ℂ] X.Space n))

theorem tendsto_trace (T : X.Space n →L[ℂ] X.Space m) :
    Tendsto (fun l => RCLike.re (trace (resolventProduct T l))) atTop (𝓝 (dim T.kerᗮ)) := by
  have h : Tendsto (fun l => trace (resolventProduct T l)) atTop
      (𝓝 (∑ j, ⟪PiLp.single 2 j X.ξ, T.kerᗮ.starProjection (PiLp.single 2 j X.ξ)⟫_ℂ)) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.inner (tendsto_gram_gramEquiv_symm T _)
  have he := (RCLike.continuous_re.tendsto _).comp h
  rw [map_sum] at he
  have hh := T.ker.isClosed_orthogonal.submodule_topologicalClosure_eq
  unfold dim
  simpa only [Function.comp_def, re_inner_starProjection_right, starProjection_eq_of_eq hh] using he

theorem Equivariant.rank_nullity {T : X.Space n →L[ℂ] X.Space m} (h : Equivariant T) :
    dim T.range + dim T.ker = n := by
  have he (l : ℕ) : trace (resolventProduct (T†) l) = trace (resolventProduct T l) := by
    have ht := trace_comm h (h.adjoint.comp
      (h.adjoint.inverse (Nat.one_div_pos_of_nat (n := l))))
    unfold resolventProduct trace at *
    simp only [comp_apply, ContinuousLinearEquiv.coe_coe, adjoint_adjoint,
      gramEquiv_adjoint_symm_apply] at ht ⊢
    exact ht
  have hs := (tendsto_trace (T†)).congr fun l => by rw [he l]
  have hr : T.range.topologicalClosure = (T†).kerᗮ := by
    rw [orthogonal_ker, adjoint_adjoint]
  rw [← dim_closure T.range, hr, tendsto_nhds_unique hs (tendsto_trace T), add_comm,
    dim_orthogonal]

theorem Equivariant.dim_range_eq {T : X.Space n →L[ℂ] X.Space m}
    {U : X.Space n →L[ℂ] X.Space k} (h : Equivariant T) (g : Equivariant U)
    (he : T.ker = U.ker) : dim T.range = dim U.range := by
  have ht := h.rank_nullity
  rw [he] at ht
  exact add_right_cancel (ht.trans g.rank_nullity.symm)

end B0194.TracialRepresentation

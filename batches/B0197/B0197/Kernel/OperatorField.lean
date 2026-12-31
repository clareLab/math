module

public import B0197.Kernel.Energy
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure OperatorField (k : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  toFun : Heis k → HorizontalSpace k →L[ℝ] H
  continuous_apply : ∀ e, Continuous fun x => toFun x e
  bound : ℝ
  norm_le : ∀ x, ‖toFun x‖ ≤ bound
  range : ℝ
  inner_eq_zero : ∀ x y e e', range ≤ heisDist x y → inner ℝ (toFun x e) (toFun y e') = 0

namespace OperatorField

omit [CompleteSpace H] in
theorem bound_nonneg (v : OperatorField k H) : 0 ≤ v.bound :=
  (norm_nonneg _).trans (v.norm_le 1)

theorem eq_sum_inner_single (u : HorizontalSpace k) :
    u = ∑ s, inner ℝ (EuclideanSpace.single s (1 : ℝ)) u • EuclideanSpace.single s (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k ⊕ Fin k) ℝ).sum_repr u]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [EuclideanSpace.inner_single_left]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_one, one_mul]

theorem adjoint_apply_eq_sum (v : OperatorField k H) (a : H) (x : Heis k) :
    (ContinuousLinearMap.adjoint (v.toFun x)) a =
      ∑ s, inner ℝ (v.toFun x (EuclideanSpace.single s 1)) a •
        EuclideanSpace.single s (1 : ℝ) := by
  conv_lhs => rw [eq_sum_inner_single ((ContinuousLinearMap.adjoint (v.toFun x)) a)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]

theorem continuous_adjoint_apply (v : OperatorField k H) (a : H) :
    Continuous fun x => (ContinuousLinearMap.adjoint (v.toFun x)) a := by
  simp only [adjoint_apply_eq_sum]
  refine continuous_finsetSum _ fun s _ => ?_
  have h : Continuous fun x => inner ℝ (v.toFun x (EuclideanSpace.single s 1)) a :=
    (v.continuous_apply _).inner continuous_const
  exact h.smul continuous_const

theorem norm_adjoint_apply_le (v : OperatorField k H) (a : H) (x : Heis k) :
    ‖(ContinuousLinearMap.adjoint (v.toFun x)) a‖ ≤ v.bound * ‖a‖ := by
  refine ((ContinuousLinearMap.adjoint (v.toFun x)).le_opNorm a).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (v.norm_le x) (norm_nonneg a)

omit [CompleteSpace H] in
theorem eventually_inner_eq_zero_of_mem_span (hk : 0 < k) (v : OperatorField k H)
    (e : HorizontalSpace k) {a : H}
    (ha : a ∈ Submodule.span ℝ (Set.range fun p : Heis k × HorizontalSpace k => v.toFun p.1 p.2)) :
    ∃ R : ℝ, ∀ x, R < heisDist 1 x → inner ℝ (v.toFun x e) a = 0 := by
  induction ha using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨⟨y, e'⟩, rfl⟩ := hb
    refine ⟨heisDist 1 y + v.range, fun x hx => v.inner_eq_zero x y e e' ?_⟩
    have h := heisDist_triangle hk 1 y x
    rw [heisDist_comm y x] at h
    linarith
  | zero => exact ⟨0, fun x _ => inner_zero_right _⟩
  | add b c _ _ hb hc =>
    obtain ⟨R₁, h₁⟩ := hb
    obtain ⟨R₂, h₂⟩ := hc
    refine ⟨max R₁ R₂, fun x hx => ?_⟩
    rw [inner_add_right, h₁ x ((le_max_left _ _).trans_lt hx),
      h₂ x ((le_max_right _ _).trans_lt hx), add_zero]
  | smul c b _ hb =>
    obtain ⟨R, h⟩ := hb
    exact ⟨R, fun x hx => by rw [inner_smul_right, h x hx, mul_zero]⟩

theorem eventually_gt_heisDist (hk : 0 < k) (R : ℝ) :
    ∀ᶠ x in cocompact (Heis k), R < heisDist 1 x := by
  have : Fact (0 < k) := ⟨hk⟩
  filter_upwards [(isCompact_closedBall_one (k := k) R).compl_mem_cocompact] with x hx
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_eq_heisDist, not_le, heisDist_comm] at hx
  exact hx

theorem tendsto_inner_cocompact (hk : 0 < k) (v : OperatorField k H) (e : HorizontalSpace k)
    (a : H) : Tendsto (fun x => inner ℝ (v.toFun x e) a) (cocompact (Heis k)) (𝓝 0) := by
  set S := Submodule.span ℝ (Set.range fun p : Heis k × HorizontalSpace k => v.toFun p.1 p.2)
  obtain ⟨b, hb, c, hc, rfl⟩ := S.topologicalClosure.exists_add_mem_mem_orthogonal a
  have hmem : ∀ x, v.toFun x e ∈ S.topologicalClosure := fun x =>
    S.le_topologicalClosure (Submodule.subset_span ⟨(x, e), rfl⟩)
  simp only [inner_add_right, Submodule.inner_right_of_mem_orthogonal (hmem _) hc, add_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := v.bound * ‖e‖ + 1
  have hC : 0 < C := by
    have := v.bound_nonneg
    positivity
  have hb' : b ∈ closure (S : Set H) := by rwa [← Submodule.topologicalClosure_coe]
  obtain ⟨b', hb'S, hbb'⟩ := Metric.mem_closure_iff.1 hb' (ε / C) (div_pos hε hC)
  obtain ⟨R, hR⟩ := eventually_inner_eq_zero_of_mem_span hk v e hb'S
  filter_upwards [eventually_gt_heisDist hk R] with x hx
  rw [Real.dist_eq, sub_zero]
  have h1 : inner ℝ (v.toFun x e) b = inner ℝ (v.toFun x e) (b - b') := by
    rw [inner_sub_right, hR x hx, sub_zero]
  have hvle : ‖v.toFun x e‖ ≤ C := by
    have := mul_le_mul_of_nonneg_right (v.norm_le x) (norm_nonneg e)
    linarith [(v.toFun x).le_opNorm e]
  have hlt : ‖b - b'‖ < ε / C := by rwa [← dist_eq_norm]
  rw [h1]
  calc |inner ℝ (v.toFun x e) (b - b')| ≤ ‖v.toFun x e‖ * ‖b - b'‖ := abs_real_inner_le_norm _ _
    _ ≤ C * ‖b - b'‖ := mul_le_mul_of_nonneg_right hvle (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hlt hC
    _ = ε := by field_simp

theorem tendsto_adjoint_cocompact (hk : 0 < k) (v : OperatorField k H) (a : H) :
    Tendsto (fun x => (ContinuousLinearMap.adjoint (v.toFun x)) a) (cocompact (Heis k)) (𝓝 0) := by
  have h := tendsto_finsetSum (Finset.univ : Finset (Fin k ⊕ Fin k)) fun s _ =>
    (tendsto_inner_cocompact hk v (EuclideanSpace.single s 1) a).abs
  simp only [abs_zero, Finset.sum_const_zero] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [adjoint_apply_eq_sum]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun s _ => ?_))
  rw [norm_smul, EuclideanSpace.orthonormal_single.1 s, mul_one, Real.norm_eq_abs]

def synthesis (hk : 0 < k) (v : OperatorField k H) (a : H) : HorizontalFields k where
  toFun x := (ContinuousLinearMap.adjoint (v.toFun x)) a
  continuous_toFun := v.continuous_adjoint_apply a
  zero_at_infty' := v.tendsto_adjoint_cocompact hk a

theorem synthesis_apply (hk : 0 < k) (v : OperatorField k H) (a : H) (x : Heis k) :
    v.synthesis hk a x = (ContinuousLinearMap.adjoint (v.toFun x)) a := rfl

theorem norm_synthesis_le (hk : 0 < k) (v : OperatorField k H) (a : H) :
    ‖v.synthesis hk a‖ ≤ v.bound * ‖a‖ := by
  have := v.bound_nonneg
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (by positivity)]
  exact fun x => v.norm_adjoint_apply_le a x

def synthesisMap (hk : 0 < k) (v : OperatorField k H) : H →L[ℝ] HorizontalFields k :=
  LinearMap.mkContinuous
    { toFun := v.synthesis hk
      map_add' := fun a b => by
        ext x : 1
        exact map_add (ContinuousLinearMap.adjoint (v.toFun x)) a b
      map_smul' := fun c a => by
        ext x : 1
        exact map_smul (ContinuousLinearMap.adjoint (v.toFun x)) c a }
    v.bound (v.norm_synthesis_le hk)

theorem synthesisMap_apply (hk : 0 < k) (v : OperatorField k H) (a : H) :
    v.synthesisMap hk a = v.synthesis hk a := rfl

def transform (hk : 0 < k) (v : OperatorField k H) (Λ : StrongDual ℝ (HorizontalFields k)) : H :=
  (InnerProductSpace.toDual ℝ H).symm (Λ.comp (v.synthesisMap hk))

theorem inner_transform (hk : 0 < k) (v : OperatorField k H)
    (Λ : StrongDual ℝ (HorizontalFields k)) (a : H) :
    inner ℝ (v.transform hk Λ) a = Λ (v.synthesis hk a) := by
  rw [transform, InnerProductSpace.toDual_symm_apply]
  rfl

theorem transform_add (hk : 0 < k) (v : OperatorField k H)
    (Λ Λ' : StrongDual ℝ (HorizontalFields k)) :
    v.transform hk (Λ + Λ') = v.transform hk Λ + v.transform hk Λ' :=
  ext_inner_right ℝ fun b => by
    rw [inner_add_left, inner_transform, inner_transform, inner_transform]
    rfl

theorem transform_smul (hk : 0 < k) (v : OperatorField k H) (c : ℝ)
    (Λ : StrongDual ℝ (HorizontalFields k)) :
    v.transform hk (c • Λ) = c • v.transform hk Λ :=
  ext_inner_right ℝ fun b => by
    rw [real_inner_smul_left, inner_transform, inner_transform]
    rfl

theorem transform_sub (hk : 0 < k) (v : OperatorField k H)
    (Λ Λ' : StrongDual ℝ (HorizontalFields k)) :
    v.transform hk (Λ - Λ') = v.transform hk Λ - v.transform hk Λ' := by
  have hn : v.transform hk (-Λ') = -v.transform hk Λ' := by
    rw [← neg_one_smul ℝ Λ', transform_smul, neg_one_smul]
  rw [sub_eq_add_neg Λ Λ', transform_add, hn, ← sub_eq_add_neg]

theorem norm_transform_le (hk : 0 < k) (v : OperatorField k H)
    (Λ : StrongDual ℝ (HorizontalFields k)) : ‖v.transform hk Λ‖ ≤ v.bound * ‖Λ‖ := by
  rw [transform, LinearIsometryEquiv.norm_map]
  refine (Λ.opNorm_comp_le _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ v.bound_nonneg _)
    (norm_nonneg Λ)

theorem integral_inner_eq (hk : 0 < k) (v : OperatorField k H)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    {m : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m)
    (x : Heis k) (e : HorizontalSpace k) :
    ∫ y, inner ℝ (v.toFun y (σ y)) (v.toFun x e) ∂m = inner ℝ (v.transform hk Λ) (v.toFun x e) := by
  rw [inner_transform, hrep]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm

theorem norm_transform_sq (hk : 0 < k) (v : OperatorField k H)
    {Λ : StrongDual ℝ (HorizontalFields k)} {σ : Heis k → HorizontalSpace k}
    {m : Measure (Heis k)} (hrep : ∀ G : HorizontalFields k, Λ G = ∫ x, inner ℝ (σ x) (G x) ∂m) :
    ‖v.transform hk Λ‖ ^ 2 = ∫ x, ∫ y, inner ℝ (v.toFun y (σ y)) (v.toFun x (σ x)) ∂m ∂m := by
  rw [← real_inner_self_eq_norm_sq, inner_transform, hrep]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show inner ℝ (σ x) ((ContinuousLinearMap.adjoint (v.toFun x)) (v.transform hk Λ)) = _
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (v.transform hk Λ)]
  exact (integral_inner_eq hk v hrep x (σ x)).symm

end OperatorField

end

end B0197

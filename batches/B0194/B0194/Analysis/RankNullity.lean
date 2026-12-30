module

public import B0194.Analysis.Trace

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical
open Filter Topology ContinuousLinearMap

section Projection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem starProjection_eq_of_eq {K K' : Submodule ℂ E} [K.HasOrthogonalProjection]
    [K'.HasOrthogonalProjection] (h : K = K') (x : E) :
    K.starProjection x = K'.starProjection x := by
  subst h
  rfl

theorem re_inner_starProjection_right (K : Submodule ℂ E) [K.HasOrthogonalProjection] (v : E) :
    RCLike.re ⟪v, K.starProjection v⟫_ℂ = ‖K.starProjection v‖ ^ 2 := by
  rw [← K.inner_starProjection_left_eq_right, K.re_inner_starProjection_eq_normSq,
    K.starProjection_apply, Submodule.norm_coe]

end Projection

section Gram

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem gramEquiv_adjoint_symm_apply (T : E →L[ℂ] F) {ε : ℝ} (hε : 0 < ε) (v : E) :
    (gramEquiv (T†) hε).symm (T v) = T ((gramEquiv T hε).symm v) := by
  have h : gramShift (T†) ε (T ((gramEquiv T hε).symm v)) = T v := by
    rw [gramShift_apply, adjoint_adjoint, ← map_smul, ← map_add, ← gramShift_apply,
      gramShift_gramEquiv_symm]
  conv_lhs => rw [← h]
  exact gramEquiv_symm_gramShift _ _ _

end Gram

variable {ι κ G : Type*} [Group G]

def vnDim [Fintype ι] (V : Submodule ℂ (L2 (ι × G))) : ℝ :=
  ∑ i, ‖V.topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2

theorem vnRank_eq_vnDim [Fintype ι] [Fintype κ] (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    vnRank A = vnDim (opRange A) :=
  rfl

theorem tendsto_re_sum_inner_gram [Fintype κ] (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) :
    Tendsto (fun k : ℕ => RCLike.re (∑ j : κ, ⟪lp.single 2 (j, (1 : G)) (1 : ℂ),
      (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm
        (lp.single 2 (j, (1 : G)) 1)))⟫_ℂ)) atTop
      (𝓝 (∑ j : κ, ‖(T.ker)ᗮ.starProjection (lp.single 2 (j, (1 : G)) 1)‖ ^ 2)) := by
  have h : Tendsto (fun k : ℕ => ∑ j : κ, ⟪lp.single 2 (j, (1 : G)) (1 : ℂ),
      (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm
        (lp.single 2 (j, (1 : G)) 1)))⟫_ℂ) atTop
      (𝓝 (∑ j : κ, ⟪lp.single 2 (j, (1 : G)) (1 : ℂ),
        (T.ker)ᗮ.starProjection (lp.single 2 (j, (1 : G)) 1)⟫_ℂ)) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.inner (tendsto_gram_gramEquiv_symm T _)
  have h2 := (RCLike.continuous_re.tendsto _).comp h
  rw [map_sum] at h2
  simpa only [Function.comp_def, re_inner_starProjection_right] using h2

theorem sum_norm_sq_orthogonal_ker_adjoint [Fintype ι] [Fintype κ]
    (T : L2 (κ × G) →L[ℂ] L2 (ι × G)) (hT : CommutesWithRightTranslations T) :
    ∑ i : ι, ‖((T†).ker)ᗮ.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2 =
      ∑ j : κ, ‖(T.ker)ᗮ.starProjection (lp.single 2 (j, (1 : G)) 1)‖ ^ 2 := by
  have hab : ∀ k : ℕ, (∑ i : ι, ⟪lp.single 2 (i, (1 : G)) (1 : ℂ),
      ((T†)†) ((T†) ((gramEquiv (T†) (Nat.one_div_pos_of_nat (n := k))).symm
        (lp.single 2 (i, (1 : G)) 1)))⟫_ℂ) =
      ∑ j : κ, ⟪lp.single 2 (j, (1 : G)) (1 : ℂ),
        (T†) (T ((gramEquiv T (Nat.one_div_pos_of_nat (n := k))).symm
          (lp.single 2 (j, (1 : G)) 1)))⟫_ℂ := by
    intro k
    have htr := sum_inner_single_comp (inst := inferInstance) (inst' := inferInstance) T
      ((T†).comp
      ((gramEquiv (T†) (Nat.one_div_pos_of_nat (n := k))).symm :
        L2 (ι × G) →L[ℂ] L2 (ι × G))) hT
      (hT.adjoint.comp (hT.adjoint.gramEquiv_symm _))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      gramEquiv_adjoint_symm_apply] at htr
    simp only [adjoint_adjoint]
    exact htr
  have hA := tendsto_re_sum_inner_gram T
  have hB := tendsto_re_sum_inner_gram (T†)
  have hB' := hB.congr fun k => by rw [hab k]
  exact tendsto_nhds_unique hB' hA

theorem vnDim_range_add_vnDim_ker [Fintype ι] [Fintype κ] (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (hT : CommutesWithRightTranslations T) :
    vnDim (T.range) + vnDim (T.ker) = Fintype.card κ := by
  have : CompleteSpace (T.ker) := T.isClosed_ker.completeSpace_coe
  have hK1 : (T.range).topologicalClosure = ((T†).ker)ᗮ := by
    rw [orthogonal_ker, adjoint_adjoint]
  have hK2 : (T.ker).topologicalClosure = T.ker :=
    IsClosed.submodule_topologicalClosure_eq T.isClosed_ker
  have h1 : vnDim (T.range) =
      ∑ i : ι, ‖((T†).ker)ᗮ.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ => by rw [starProjection_eq_of_eq hK1]
  have h2 : vnDim (T.ker) =
      ∑ j : κ, ‖(T.ker).starProjection (lp.single 2 (j, (1 : G)) 1)‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ => by rw [starProjection_eq_of_eq hK2]
  have hpy : ∀ j : κ, ‖(T.ker)ᗮ.starProjection (lp.single 2 (j, (1 : G)) 1)‖ ^ 2 +
      ‖(T.ker).starProjection (lp.single 2 (j, (1 : G)) 1)‖ ^ 2 = 1 := by
    intro j
    rw [add_comm, ← Submodule.norm_sq_eq_add_norm_sq_starProjection,
      lp.norm_single (by norm_num), norm_one, one_pow]
  rw [h1, h2, sum_norm_sq_orthogonal_ker_adjoint T hT, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun j _ => hpy j]
  simp

end B0194

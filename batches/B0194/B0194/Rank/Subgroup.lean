module

public import B0194.Rank.Compression

@[expose] public noncomputable section

namespace B0194

open scoped InnerProductSpace InnerProduct Classical
open ContinuousLinearMap

section Sums

variable {G : Type*} [Group G] {ι : Type*} [Fintype ι]

theorem vnDim_eq_sum [DecidableEq (ι × G)] (V : Submodule ℂ (L2 (ι × G))) :
    vnDim V = ∑ i, ‖V.topologicalClosure.starProjection (lp.single 2 (i, (1 : G)) 1)‖ ^ 2 := by
  unfold vnDim
  congr!

end Sums

section Subgroup

variable {G : Type*} [Group G] (H : Subgroup G)

theorem subgroupEmbedding_injective (ι : Type*) :
    Function.Injective fun p : ι × H => (p.1, (p.2 : G)) := by
  rintro ⟨i, h⟩ ⟨i', h'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  rw [Subtype.ext he]

def subgroupExtend (ι : Type*) : L2 (ι × H) →L[ℂ] L2 (ι × G) :=
  l2Extend _ (subgroupEmbedding_injective H ι)

def subgroupRestrict (ι : Type*) : L2 (ι × G) →L[ℂ] L2 (ι × H) :=
  l2Restrict _ (subgroupEmbedding_injective H ι)

variable {ι κ : Type*}

theorem subgroupRestrict_apply (x : L2 (ι × G)) (i : ι) (h : H) :
    (subgroupRestrict H ι x : ι × H → ℂ) (i, h) = (x : ι × G → ℂ) (i, h) :=
  rfl

theorem subgroupExtend_apply_mem (u : L2 (ι × H)) (i : ι) (h : H) :
    (subgroupExtend H ι u : ι × G → ℂ) (i, h) = (u : ι × H → ℂ) (i, h) :=
  l2Extend_apply_self _ _ u (i, h)

theorem subgroupExtend_apply_of_not_mem (u : L2 (ι × H)) (i : ι) {g : G} (hg : g ∉ H) :
    (subgroupExtend H ι u : ι × G → ℂ) (i, g) = 0 :=
  l2Extend_apply_of_not_mem _ _ u (i, g) fun b hb => hg (by
    have h1 : (b.2 : G) = g := (Prod.ext_iff.1 hb).2
    rw [← h1]
    exact b.2.2)

theorem inner_subgroupExtend_left (u : L2 (ι × H)) (x : L2 (ι × G)) :
    ⟪subgroupExtend H ι u, x⟫_ℂ = ⟪u, subgroupRestrict H ι x⟫_ℂ := by
  unfold subgroupExtend subgroupRestrict l2Extend
  exact adjoint_inner_left _ _ _

theorem norm_subgroupExtend (u : L2 (ι × H)) : ‖subgroupExtend H ι u‖ = ‖u‖ :=
  norm_l2Extend _ _ u

theorem subgroupExtend_single (i : ι) :
    subgroupExtend H ι (lp.single 2 (i, (1 : H)) 1) = lp.single 2 (i, (1 : G)) 1 := by
  rw [subgroupExtend, l2Extend_single]
  rfl

theorem lmul_mapDomain_coe (a : MonoidAlgebra ℂ H) (F : G → ℂ) (h : H) :
    lmul (MonoidAlgebra.mapDomain ((↑) : H → G) a) F h = lmul a (fun t => F t) h := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [lmul_zero_left]
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, lmul_add_left, lmul_add_left, Pi.add_apply, Pi.add_apply,
      ha, hb]
  | single t r =>
    rw [MonoidAlgebra.mapDomain_single, lmul_single, lmul_single]
    rfl

theorem lmul_mapDomain_coe_of_not_mem (a : MonoidAlgebra ℂ H) (F : G → ℂ)
    (hF : ∀ g : G, g ∉ H → F g = 0) {g : G} (hg : g ∉ H) :
    lmul (MonoidAlgebra.mapDomain ((↑) : H → G) a) F g = 0 := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp [lmul_zero_left]
  | add a b ha hb =>
    rw [MonoidAlgebra.mapDomain_add, lmul_add_left, Pi.add_apply, ha, hb, add_zero]
  | single t r =>
    rw [MonoidAlgebra.mapDomain_single, lmul_single]
    dsimp only
    rw [hF _ fun hm => hg ?_, mul_zero]
    have h2 := H.mul_mem t.2 hm
    rwa [mul_inv_cancel_left] at h2

variable [Fintype ι] [Fintype κ]

theorem convolveCLM_map_subgroupExtend (M : Matrix ι κ (MonoidAlgebra ℂ H)) (u : L2 (κ × H)) :
    convolveCLM (M.map (MonoidAlgebra.mapDomain ((↑) : H → G))) (subgroupExtend H κ u) =
      subgroupExtend H ι (convolveCLM M u) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, g⟩ := p
  rw [convolveCLM_apply, convolve_eq_sum_lmul]
  dsimp only
  by_cases hg : g ∈ H
  · obtain ⟨h, rfl⟩ : ∃ h : H, (h : G) = g := ⟨⟨g, hg⟩, rfl⟩
    rw [subgroupExtend_apply_mem, convolveCLM_apply, convolve_eq_sum_lmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply, lmul_mapDomain_coe]
    congr 1
    funext t
    exact subgroupExtend_apply_mem H u j t
  · rw [subgroupExtend_apply_of_not_mem H _ i hg]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.map_apply]
    exact lmul_mapDomain_coe_of_not_mem H _ _
      (fun g' hg' => subgroupExtend_apply_of_not_mem H u j hg') hg

theorem subgroupRestrict_convolveCLM (M : Matrix ι κ (MonoidAlgebra ℂ H)) (x : L2 (κ × G)) :
    subgroupRestrict H ι (convolveCLM (M.map (MonoidAlgebra.mapDomain ((↑) : H → G))) x) =
      convolveCLM M (subgroupRestrict H κ x) := by
  refine lp.ext (funext fun p => ?_)
  obtain ⟨i, h⟩ := p
  rw [subgroupRestrict_apply, convolveCLM_apply, convolveCLM_apply, convolve_eq_sum_lmul,
    convolve_eq_sum_lmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, lmul_mapDomain_coe]
  rfl

theorem starProjection_subgroupExtend (M : Matrix ι κ (MonoidAlgebra ℂ H)) (v : L2 (ι × H)) :
    Submodule.starProjection
        (convolveCLM (M.map (MonoidAlgebra.mapDomain ((↑) : H → G)))).range.topologicalClosure
        (subgroupExtend H ι v) =
      subgroupExtend H ι ((convolveCLM M).range.topologicalClosure.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · have hP := (convolveCLM M).range.topologicalClosure.starProjection_apply_mem v
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hP ⊢
    refine map_mem_closure (subgroupExtend H ι).continuous hP ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨subgroupExtend H κ u, convolveCLM_map_subgroupExtend H M u⟩
  · intro w hw
    have hle :
        (convolveCLM (M.map (MonoidAlgebra.mapDomain ((↑) : H → G)))).range.topologicalClosure ≤
        LinearMap.ker (innerSL ℂ (subgroupExtend H ι v - subgroupExtend H ι
          ((convolveCLM M).range.topologicalClosure.starProjection v))).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
      rintro _ ⟨x, rfl⟩
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      rw [← map_sub, inner_subgroupExtend_left, subgroupRestrict_convolveCLM]
      exact (convolveCLM M).range.topologicalClosure.starProjection_inner_eq_zero v _
        ((convolveCLM M).range.le_topologicalClosure ⟨_, rfl⟩)
    exact hle hw

theorem vnRank_map_subtype (M : Matrix ι κ (MonoidAlgebra ℂ H)) :
    vnRank (M.map (MonoidAlgebra.mapDomain ((↑) : H → G))) = vnRank M := by
  rw [vnRank_eq_vnDim, vnRank_eq_vnDim, opRange_eq_range, opRange_eq_range, vnDim_eq_sum,
    vnDim_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← subgroupExtend_single, starProjection_subgroupExtend, norm_subgroupExtend]

end Subgroup

end B0194

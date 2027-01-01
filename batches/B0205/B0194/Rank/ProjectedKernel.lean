module

public import B0194.Rank.Cut
public import B0194.Rank.PositivePrimitive
public import B0194.Rank.Twisting

@[expose] public noncomputable section

namespace B0194

open Matrix

variable {G : Type*} [Group G] {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]

def firstProjection (κ μ G : Type*) : L2 ((κ ⊕ μ) × G) →L[ℂ] L2 (κ × G) :=
  coordinateRestrict Sum.inl fun _ _ h => Sum.inl.inj h

def secondProjection (κ μ G : Type*) : L2 ((κ ⊕ μ) × G) →L[ℂ] L2 (μ × G) :=
  coordinateRestrict Sum.inr fun _ _ h => Sum.inr.inj h

def secondInclusion (κ μ G : Type*) : L2 (μ × G) →L[ℂ] L2 ((κ ⊕ μ) × G) :=
  coordinateExtend Sum.inr fun _ _ h => Sum.inr.inj h

variable (A : Matrix ι κ (MonoidAlgebra ℂ G)) (B : Matrix ι μ (MonoidAlgebra ℂ G))

theorem convolveCLM_fromCols (x : L2 ((κ ⊕ μ) × G)) :
    convolveCLM (fromCols A B) x = convolveCLM A (firstProjection κ μ G x) +
      convolveCLM B (secondProjection κ μ G x) := by
  refine lp.ext (funext fun p => ?_)
  rw [lp.coeFn_add, Pi.add_apply, convolveCLM_apply, convolveCLM_apply, convolveCLM_apply,
    convolve_eq_sum_lmul, Fintype.sum_sum_type]
  rfl

theorem ker_firstProjection_inf :
    (firstProjection κ μ G).ker ⊓ (convolveCLM (fromCols A B)).ker =
      (convolveCLM B).ker.map (secondInclusion κ μ G).toLinearMap := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hl, hr⟩ := hx
    change firstProjection κ μ G x = 0 at hl
    change convolveCLM (fromCols A B) x = 0 at hr
    rw [convolveCLM_fromCols, hl, map_zero, zero_add] at hr
    refine ⟨secondProjection κ μ G x, hr, ?_⟩
    change secondInclusion κ μ G (secondProjection κ μ G x) = x
    refine lp.ext (funext fun p => ?_)
    obtain ⟨i | i, g⟩ := p
    · refine (coordinateExtend_apply_of_not_mem (Sum.inr : μ → κ ⊕ μ)
        (fun _ _ h => Sum.inr.inj h) (secondProjection κ μ G x) (Sum.inl i)
        (fun _ => Sum.inr_ne_inl) g).trans ?_
      exact congrArg (fun y : L2 (κ × G) => (y : κ × G → ℂ) (i, g)) hl.symm
    · exact coordinateExtend_apply_self _ _ _ i g
  · rintro _ ⟨x, hx, rfl⟩
    have hl : firstProjection κ μ G (secondInclusion κ μ G x) = 0 :=
      coordinateRestrict_coordinateExtend_of_ne _ _ _ _ (fun _ _ => Sum.inr_ne_inl) x
    have hr : secondProjection κ μ G (secondInclusion κ μ G x) = x :=
      coordinateRestrict_coordinateExtend _ _ x
    refine ⟨hl, ?_⟩
    change convolveCLM (fromCols A B) (secondInclusion κ μ G x) = 0
    rw [convolveCLM_fromCols, hl, hr, map_zero, zero_add]
    exact hx

theorem invariant_convolution_kernel :
    IsRightInvariant (convolveCLM A).ker := by
  intro g x hx
  change convolveCLM A x = 0 at hx
  change convolveCLM A (rightTranslate g x) = 0
  rw [convolveCLM_commutes A g x, hx, map_zero]

def projectedKernel : InvariantSubspace κ G :=
  ⟨((convolveCLM (fromCols A B)).ker.map
      (firstProjection κ μ G).toLinearMap).topologicalClosure,
    Submodule.isClosed_topologicalClosure _, IsRightInvariant.closure (by
      rintro g _ ⟨x, hx, rfl⟩
      exact ⟨rightTranslate g x, invariant_convolution_kernel _ g x hx, rfl⟩)⟩

theorem dim_projectedKernel :
    InvariantSubspace.dim (projectedKernel A B) = (vnRankSylvester G).ppLength A B := by
  have ht : CommutesWithRightTranslations (firstProjection κ μ G) :=
    coordinateRestrict_commutes _ _
  have hk := vnDim_map_add_vnDim_ker_inf _ ht _ (convolveCLM (fromCols A B)).isClosed_ker
    (invariant_convolution_kernel _)
  have he : vnDim ((convolveCLM B).ker.map (secondInclusion κ μ G).toLinearMap) =
      vnDim (convolveCLM B).ker :=
    vnDim_map_coordinateExtend (Sum.inr : μ → κ ⊕ μ) (fun _ _ h => Sum.inr.inj h) _
  rw [ker_firstProjection_inf, he] at hk
  have ha := vnRank_add_vnDim_ker' (fromCols A B)
  rw [Fintype.card_sum, Nat.cast_add] at ha
  have hb := vnRank_add_vnDim_ker' B
  unfold InvariantSubspace.dim projectedKernel SylvesterRank.ppLength
  rw [vnDim_closure, rankOf_vnRankSylvester, rankOf_vnRankSylvester]
  linarith

end B0194

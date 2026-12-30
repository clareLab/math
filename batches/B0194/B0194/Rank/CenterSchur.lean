module

public import B0194.Rank.CenterColumns
public import B0194.Rank.ProjectedImage

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace Matrix
open scoped InnerProductSpace Classical

variable {ι κ μ G : Type*} [Group G] [Fintype ι] [Fintype κ] [Fintype μ]

theorem convolveCLM_add_matrix (A B : Matrix ι κ (MonoidAlgebra ℂ G)) (x : L2 (κ × G)) :
    convolveCLM (A + B) x = convolveCLM A x + convolveCLM B x := by
  refine lp.ext (funext fun ⟨i, g⟩ => ?_)
  simp only [lp.coeFn_add, Pi.add_apply, convolveCLM_apply, convolve_eq_sum_lmul,
    Matrix.add_apply, lmul_add_left, Finset.sum_add_distrib]

theorem centerRank_schur [DecidableEq μ] (A : Matrix ι κ (MonoidAlgebra ℂ G))
    (B : Matrix ι μ (MonoidAlgebra ℂ G)) (C : Matrix μ κ (MonoidAlgebra ℂ G))
    (U V : Matrix μ μ (MonoidAlgebra ℂ G)) (hu : U * V = 1) (hv : V * U = 1) :
    centerRank (fromBlocks A B C U) = centerRank (A - B * V * C) +
      Fintype.card μ • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  let L := fromRows A C
  let R := fromRows B U
  let D := A - B * V * C
  have hU (x) : convolveCLM V (convolveCLM U x) = x := by
    rw [← ContinuousLinearMap.comp_apply, ← convolveCLM_mul, hv, convolveCLM_one]
  have hk : (convolveCLM R).ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot, ← hU x]
    have hm := (ker_convolveCLM_fromRows B U).le hx
    rw [show convolveCLM U x = 0 from hm.2, map_zero]
  have he (x) : convolveCLM D x + convolveCLM B (convolveCLM V (convolveCLM C x)) =
      convolveCLM A x := by
    have h : D + B * V * C = A := sub_add_cancel _ _
    have hh := convolveCLM_add_matrix D (B * V * C) x
    rw [h, convolveCLM_mul, convolveCLM_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply] at hh
    exact hh.symm
  have hp : (projectedKernel L R).1 = (convolveCLM D).ker := by
    apply le_antisymm
    · let K : InvariantSubspace κ G :=
        ⟨(convolveCLM D).ker, (convolveCLM D).isClosed_ker, invariant_convolution_kernel D⟩
      change projectedKernel L R ≤ K
      rw [projectedKernel_le_iff]
      intro x y h
      have h₁ := congrArg (firstProjection ι μ G) h
      have h₂ := congrArg (secondProjection ι μ G) h
      unfold L R at h₁ h₂
      rw [firstProjection_fromRows, firstProjection_fromRows] at h₁
      rw [secondProjection_fromRows, secondProjection_fromRows] at h₂
      have hh := he x
      rw [h₂, hU, h₁] at hh
      exact add_right_cancel (hh.trans (zero_add _).symm)
    · intro x hx
      rw [mem_projectedKernel_iff]
      apply Submodule.le_topologicalClosure
      refine ⟨convolveCLM V (convolveCLM C x), ?_⟩
      change convolveCLM (fromRows B U) _ = convolveCLM (fromRows A C) _
      apply eq_of_projections
      · rw [firstProjection_fromRows, firstProjection_fromRows]
        have hh := he x
        rwa [show convolveCLM D x = 0 from hx, zero_add] at hh
      · rw [secondProjection_fromRows, secondProjection_fromRows,
          ← ContinuousLinearMap.comp_apply, ← convolveCLM_mul, hu, convolveCLM_one]
  have hm : fromBlocks A B C U = fromCols L R := by
    refine Matrix.ext fun i j => ?_
    cases i <;> cases j <;> rfl
  have ho : (projectedKernel L R).1ᗮ = (convolveCLM D).kerᗮ := congrArg Submodule.orthogonal hp
  rw [hm, centerRank_fromCols, ContinuousLinearMap.ext (starProjection_eq_of_eq ho)]
  unfold centerRank
  rw [centerDimension_injective _ (convolveCLM_commutes R) hk,
    centerDimension_range _ (convolveCLM_commutes _)]

theorem centerRank_linearMatrix [DecidableEq ι] [DecidableEq κ]
    (T : TreeAction G) (o : T.V)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    centerRank (linearMatrix T o A) = centerRank A +
      Fintype.card (LinearAux T o A) • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  rw [linearMatrix, centerRank_schur _ _ _ _ _ (linearChain_mul_inverse T o A)
    (linearChainInverse_mul T o A), linear_schur]

end B0194

module

public import B0194.Rank.OrbitSupport

@[expose] public noncomputable section

namespace B0194

open scoped Classical

variable {ι ρ G : Type*} [Group G] [Fintype ι] [Fintype ρ]

theorem exists_convolution_of_finite_columns [DecidableEq (ι × G)]
    (T : L2 (ι × G) →L[ℂ] L2 (ρ × G)) (ht : CommutesWithRightTranslations T)
    (hf : ∀ j, (Function.support (T (lp.single 2 (j, 1) 1) : ρ × G → ℂ)).Finite) :
    ∃ A : Matrix ρ ι (MonoidAlgebra ℂ G), T = convolveCLM A := by
  choose c hc using fun j => exists_column _ (hf j)
  let A : Matrix ρ ι (MonoidAlgebra ℂ G) := fun i j => c j i
  have he (j) : T (lp.single 2 (j, 1) 1) = convolveCLM A (lp.single 2 (j, 1) 1) := by
    refine lp.ext (funext fun ⟨i, g⟩ => ?_)
    exact (hc j i g).symm.trans (convolveCLM_single_one A j i g).symm
  refine ⟨A, ContinuousLinearMap.ext fun x => ?_⟩
  have hx := lp.hasSum_single (p := 2) (by simp) x
  apply HasSum.unique (T.hasSum hx)
  refine ((convolveCLM A).hasSum hx).congr_fun ?_
  rintro ⟨j, g⟩
  have hs (r : ℂ) : lp.single 2 (j, g) r =
      r • rightTranslate g⁻¹ (lp.single 2 (j, 1) (1 : ℂ)) := by
    rw [rightTranslate_single, inv_inv, one_mul]
    refine lp.ext (funext fun p => ?_)
    by_cases hp : p = (j, g) <;> simp [lp.single_apply, hp]
  change T (lp.single 2 (j, g) _) = convolveCLM A (lp.single 2 (j, g) _)
  rw [hs, map_smul, map_smul, convolveCLM_commutes, ht, he]

namespace OrbitCoordinates

variable {V V' : Type*} [MulAction G V] [MulAction G V']
  {label : ι → V} {row : ρ → V'} (C : OrbitCoordinates G label) (R : OrbitCoordinates G row)

theorem exists_block_matrix (M : Matrix ρ ι (MonoidAlgebra ℂ G)) (a : C.A) (b : R.A) (u : G) :
    ∃ A : Matrix (R.J b) (C.J a) (MonoidAlgebra ℂ (R.H b)),
      C.block R (convolveCLM M) a b u = convolveCLM A := by
  apply exists_convolution_of_finite_columns _
    (C.block_commutes R _ (convolveCLM_commutes M) a b u)
  intro j
  let e := C.blockEmbedding a u (R.H b)
  let p := e (j, 1)
  have hs : (Function.support (lp.single 2 p (1 : ℂ) : ι × G → ℂ)).Finite := by
    refine (Set.finite_singleton p).subset fun q hq => ?_
    by_contra hn
    exact hq (lp.single_apply_ne _ _ _ (show q ≠ p from hn))
  unfold block restriction blockExtension
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, l2Extend_single]
  exact (finite_support_convolveCLM M _ hs).preimage
    (orbitEmbedding_injective R.r R.e R.t b).injOn

end OrbitCoordinates

end B0194

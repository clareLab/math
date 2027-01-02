module

public import B0189.Bounds
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

noncomputable section

namespace B0189

open Statements Module Matrix

section Matrices

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem rank_eq_finrank_range (A : Matrix κ κ ℂ) :
    A.rank = finrank ℂ (LinearMap.range (toEuclideanLin A)) := by
  rw [toEuclideanLin_eq_toLin_orthonormal]
  exact A.rank_eq_finrank_range_toLin _ _

theorem isOrtho_range {A B : Matrix κ κ ℂ} (h : Aᴴ * B = 0) :
    LinearMap.range (toEuclideanLin A) ⟂ LinearMap.range (toEuclideanLin B) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  change inner ℂ (toEuclideanCLM (𝕜 := ℂ) A x) (toEuclideanCLM (𝕜 := ℂ) B y) = 0
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, star_eq_conjTranspose]
  have hm : toEuclideanCLM (𝕜 := ℂ) Aᴴ (toEuclideanCLM (𝕜 := ℂ) B y) =
      toEuclideanCLM (𝕜 := ℂ) (Aᴴ * B) y := by
    rw [map_mul]
    rfl
  rw [hm, h]
  simp

theorem trace_eq_rank {P : Matrix κ κ ℂ} (hP : IsIdempotentElem P) :
    P.trace = (P.rank : ℂ) := by
  have hf : IsIdempotentElem (Matrix.toLin' P) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hP.eq]
  have h1 := (LinearMap.IsIdempotentElem.isProj_range _ hf).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ κ), LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin'] at h1
  rw [h1, Matrix.toLin'_apply']
  rfl

theorem rank_starProjection {d : ℕ} (U : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    ((toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm U.starProjection).rank = finrank ℂ U := by
  rw [rank_eq_finrank_range, ← coe_toEuclideanCLM_eq_toEuclideanLin, StarAlgEquiv.apply_symm_apply]
  exact congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (Submodule.range_starProjection U)

end Matrices

section Values

variable {ι : Type}

def projectiveValues (R : ι → ι → Prop) : Set ℝ :=
  {c | ∃ (d r : ℕ) (U : ι → Submodule ℂ (EuclideanSpace ℂ (Fin d))), 0 < r ∧
    (∀ v, finrank ℂ (U v) = r) ∧ (∀ v w, ¬ R v w → U v ⟂ U w) ∧ c = (d : ℝ) / r}

theorem div_mem_projectiveValues {R : ι → ι → Prop} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ} (hr : 0 < r)
    (U : ι → Submodule ℂ E) (hU : ∀ v, finrank ℂ (U v) = r)
    (hR : ∀ v w, ¬ R v w → U v ⟂ U w) :
    (finrank ℂ E : ℝ) / r ∈ projectiveValues R := by
  let e := (stdOrthonormalBasis ℂ E).repr
  refine ⟨finrank ℂ E, r, fun v => (U v).map e.toLinearEquiv.toLinearMap, hr, fun v => ?_,
    fun v w h => ?_, rfl⟩
  · rw [← hU v]
    exact LinearEquiv.finrank_map_eq e.toLinearEquiv (U v)
  · exact (hR v w h).map e.toLinearIsometry

theorem div_mem_projectiveValues_of_le {R : ι → ι → Prop} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ} (hr : 0 < r)
    (U : ι → Submodule ℂ E) (W : Submodule ℂ E) (hW : ∀ v, U v ≤ W)
    (hU : ∀ v, finrank ℂ (U v) = r) (hR : ∀ v w, ¬ R v w → U v ⟂ U w) :
    (finrank ℂ W : ℝ) / r ∈ projectiveValues R := by
  refine div_mem_projectiveValues hr (fun v => (U v).comap W.subtypeₗᵢ.toLinearMap)
    (fun v => ?_) (fun v w h => (hR v w h).comap W.subtypeₗᵢ)
  rw [← hU v]
  exact (Submodule.comapSubtypeEquivOfLe (hW v)).finrank_eq

theorem projectiveValues_nonneg {R : ι → ι → Prop} {c : ℝ} (hc : c ∈ projectiveValues R) :
    0 ≤ c := by
  obtain ⟨d, r, U, -, -, -, rfl⟩ := hc
  positivity

theorem one_le_of_mem_projectiveValues [Nonempty ι] {R : ι → ι → Prop} {c : ℝ}
    (hc : c ∈ projectiveValues R) : 1 ≤ c := by
  obtain ⟨d, r, U, hr, hU, -, rfl⟩ := hc
  obtain ⟨v⟩ := ‹Nonempty ι›
  have h1 : r ≤ d := by
    rw [← hU v]
    exact (Submodule.finrank_le (U v)).trans (by simp)
  rw [le_div_iff₀ (by exact_mod_cast hr), one_mul]
  exact_mod_cast h1

theorem projectiveValues_nonempty [Fintype ι] {R : ι → ι → Prop} (hR : ∀ v, R v v) :
    (projectiveValues R).Nonempty := by
  classical
  refine ⟨_, div_mem_projectiveValues (E := EuclideanSpace ℂ ι) one_pos
    (fun v => ℂ ∙ EuclideanSpace.single v (1 : ℂ)) (fun v => ?_) (fun v w h => ?_)⟩
  · exact finrank_span_singleton (by simp)
  · have hvw : v ≠ w := fun h' => h (h' ▸ hR v)
    rw [Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    simp [EuclideanSpace.inner_single_left, hvw]

theorem projectiveValues_bddBelow (R : ι → ι → Prop) : BddBelow (projectiveValues R) :=
  ⟨0, fun _ hc => projectiveValues_nonneg hc⟩

theorem projectiveValues_congr {κ : Type} [Fintype κ] {R : ι → ι → Prop} {S : κ → κ → Prop}
    (e : ι ≃ κ) (he : ∀ a b, S (e a) (e b) ↔ R a b) :
    projectiveValues S = projectiveValues R := by
  ext c
  constructor
  · rintro ⟨d, r, U, hr, hU, hS, rfl⟩
    exact ⟨d, r, fun v => U (e v), hr, fun v => hU _,
      fun v w h => hS _ _ (fun h' => h ((he v w).1 h')), rfl⟩
  · rintro ⟨d, r, U, hr, hU, hR, rfl⟩
    refine ⟨d, r, fun v => U (e.symm v), hr, fun v => hU _, fun v w h => hR _ _ ?_, rfl⟩
    intro h'
    apply h
    rw [← e.apply_symm_apply v, ← e.apply_symm_apply w, he]
    exact h'

theorem projectiveValues_ofRelation [Fintype ι] (R : ι → ι → Prop) (hr : ∀ i, R i i)
    (hs : ∀ i j, R i j → R j i) :
    projectiveValues (ofRelation R hr hs).rel = projectiveValues R :=
  projectiveValues_congr (Fintype.equivFin ι) (fun a b => by
    have h := fun x => (Fintype.equivFin ι).symm_apply_apply x
    show R ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) a))
      ((Fintype.equivFin ι).symm ((Fintype.equivFin ι) b)) ↔ R a b
    rw [h, h])

end Values

theorem complementProjectiveRank_eq (G : Graph) :
    complementProjectiveRank G = sInf (projectiveValues G.rel) := by
  rw [complementProjectiveRank]
  congr 1
  ext c
  constructor
  · rintro ⟨d, r, P, hr, hP, hG, rfl⟩
    refine ⟨d, r, fun v => LinearMap.range (toEuclideanLin (P v)), hr,
      fun v => ?_, fun v w h => isOrtho_range ?_, rfl⟩
    · rw [← rank_eq_finrank_range, (hP v).2]
    · rw [← star_eq_conjTranspose, (hP v).1.isSelfAdjoint.star_eq]
      exact hG v w h
  · rintro ⟨d, r, U, hr, hU, hG, rfl⟩
    refine ⟨d, r, fun v => (toEuclideanCLM (𝕜 := ℂ) (n := Fin d)).symm (U v).starProjection,
      hr, fun v => ⟨isStarProjection_starProjection.map _, ?_⟩, fun v w h => ?_, rfl⟩
    · rw [rank_starProjection, hU v]
    · rw [← map_mul, ContinuousLinearMap.mul_def,
        (hG v w h).starProjection_comp_starProjection, map_zero]

end B0189

end

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace B0028
open Finset Matrix Module
noncomputable section

variable {K I J L : Type*} [Field K] [Fintype I] [Fintype J] [Fintype L]

theorem support (M : Matrix I J K) :
    ∃ (P : Matrix I (Fin M.rank) K) (U : Matrix (Fin M.rank) I K)
      (V : Matrix J (Fin M.rank) K), P * (U * M) = M ∧ U * M * V = 1 := by
  classical
  let f := M.toLin'
  let r := Fin M.rank
  let e : LinearMap.range f ≃ₗ[K] (r → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin]; rfl)
  let p := (LinearMap.range f).subtype ∘ₗ e.symm.toLinearMap
  obtain ⟨u, hu⟩ := e.toLinearMap.exists_extend
  have eq : u ∘ₗ f = e.toLinearMap ∘ₗ f.rangeRestrict := by
    apply LinearMap.ext
    intro x
    exact LinearMap.congr_fun hu (f.rangeRestrict x)
  have onto : Function.Surjective (u ∘ₗ f) := by
    rw [eq]
    exact e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨v, hv⟩ := (u ∘ₗ f).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have hp : p ∘ₗ (u ∘ₗ f) = f := by
    rw [eq]
    apply LinearMap.ext
    intro x
    change (e.symm (e (f.rangeRestrict x))).val = _
    rw [e.symm_apply_apply]
    rfl
  refine ⟨p.toMatrix', u.toMatrix', v.toMatrix', ?_, ?_⟩
  · simpa only [LinearMap.toMatrix'_comp, f, LinearMap.toMatrix'_toLin'] using
      congrArg LinearMap.toMatrix' hp
  · simpa only [LinearMap.toMatrix'_comp, f, LinearMap.toMatrix'_toLin',
      LinearMap.toMatrix'_id] using
      congrArg LinearMap.toMatrix' hv

def parallel (M : Matrix I J K) (n : ℕ) : Matrix (Fin n → I) (Fin n → J) K :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

omit [Fintype I] [Fintype L] in
theorem parallel_mul (A : Matrix I J K) (B : Matrix J L K) (n : ℕ) :
    parallel (A * B) n = parallel A n * parallel B n := by
  ext x y
  simp only [parallel, of_apply, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

omit [Fintype I] in
theorem parallel_one [DecidableEq I] (n : ℕ) :
    parallel (1 : Matrix I I K) n = 1 := by
  ext x y
  by_cases same : x = y
  · subst y
    simp [parallel]
  obtain ⟨i, diff⟩ := Function.ne_iff.mp same
  rw [Matrix.one_apply_ne same]
  exact prod_eq_zero (s := univ) (mem_univ i) (Matrix.one_apply_ne diff)

theorem parallel_rank (M : Matrix I J K) (n : ℕ) :
    (parallel M n).rank = M.rank^n := by
  obtain ⟨P, U, V, recover, extract⟩ := support M
  have a := congrArg (fun B => parallel B n) recover
  have b := congrArg (fun B => parallel B n) extract
  rw [parallel_mul, parallel_mul] at a
  rw [parallel_mul, parallel_mul, parallel_one] at b
  apply le_antisymm
  · exact (congrArg Matrix.rank a.symm).le.trans ((rank_mul_le_left ..).trans
      ((rank_le_card_width _).trans_eq (by simp)))
  · have e := (rank_mul_le_left (parallel U n * parallel M n) (parallel V n)).trans
      (rank_mul_le_right ..)
    rw [b, rank_one] at e
    simpa using e

end
end B0028

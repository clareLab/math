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

theorem exists_rank_factorization (M : Matrix I J K) :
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
  have hsurj : Function.Surjective (u ∘ₗ f) := by
    rw [eq]
    exact e.surjective.comp f.surjective_rangeRestrict
  obtain ⟨v, hv⟩ := (u ∘ₗ f).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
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

def kroneckerPow (M : Matrix I J K) (n : ℕ) : Matrix (Fin n → I) (Fin n → J) K :=
  Matrix.of fun x y => ∏ i, M (x i) (y i)

omit [Fintype I] [Fintype L] in
theorem kroneckerPow_mul (A : Matrix I J K) (B : Matrix J L K) (n : ℕ) :
    kroneckerPow (A * B) n = kroneckerPow A n * kroneckerPow B n := by
  ext x y
  simp only [kroneckerPow, of_apply, Matrix.mul_apply, Fintype.prod_sum, prod_mul_distrib]

omit [Fintype I] in
theorem kroneckerPow_one [DecidableEq I] (n : ℕ) :
    kroneckerPow (1 : Matrix I I K) n = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [kroneckerPow]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  rw [Matrix.one_apply_ne hxy]
  exact prod_eq_zero (s := univ) (mem_univ i) (Matrix.one_apply_ne hi)

theorem rank_kroneckerPow (M : Matrix I J K) (n : ℕ) :
    (kroneckerPow M n).rank = M.rank^n := by
  obtain ⟨P, U, V, hPUM, hUMV⟩ := exists_rank_factorization M
  have a := congrArg (fun B => kroneckerPow B n) hPUM
  have b := congrArg (fun B => kroneckerPow B n) hUMV
  rw [kroneckerPow_mul, kroneckerPow_mul] at a
  rw [kroneckerPow_mul, kroneckerPow_mul, kroneckerPow_one] at b
  apply le_antisymm
  · exact (congrArg Matrix.rank a.symm).le.trans ((rank_mul_le_left ..).trans
      ((rank_le_card_width _).trans_eq (by simp)))
  · have e := (rank_mul_le_left (kroneckerPow U n * kroneckerPow M n) (kroneckerPow V n)).trans
      (rank_mul_le_right ..)
    rw [b, rank_one] at e
    simpa using e

end
end B0028

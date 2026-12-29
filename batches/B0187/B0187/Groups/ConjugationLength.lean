module

public import B0187.Statements.Definitions
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0187

open Statements Matrix

noncomputable section

def signVector (n : ℕ) (i : Fin n) : ℚ :=
  if i.val = 0 then -1 else 1

def adjointCoeff (n : ℕ) (p : Fin n × Fin n) : ℚ :=
  signVector n p.1 * signVector n p.2 - 1

theorem signFlip_eq (n : ℕ) : signFlip n = diagonal (signVector n) := rfl

theorem signFlip_mul_self (n : ℕ) : signFlip n * signFlip n = 1 := by
  rw [signFlip_eq, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  unfold signVector
  split_ifs <;> norm_num

theorem inv_signFlip (n : ℕ) : (signFlip n)⁻¹ = signFlip n :=
  inv_eq_left_inv (signFlip_mul_self n)

theorem rank_signFlip_sub_one {n : ℕ} (hn : 0 < n) : (signFlip n - 1).rank = 1 := by
  have h : signFlip n - 1 = diagonal fun i : Fin n => if i.val = 0 then (-2 : ℚ) else 0 := by
    rw [signFlip_eq, ← diagonal_one, diagonal_sub]
    congr 1
    funext i
    unfold signVector
    split_ifs <;> norm_num
  rw [h, rank_diagonal, Fintype.card_eq_one_iff]
  refine ⟨⟨⟨0, hn⟩, by simp⟩, ?_⟩
  rintro ⟨i, hi⟩
  apply Subtype.ext
  apply Fin.ext
  by_contra hne
  simp only at hne
  exact hi (by simp [hne])

def matrixEquiv (n : ℕ) : (Fin n × Fin n → ℚ) ≃ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ :=
  (LinearEquiv.curry ℚ ℚ (Fin n) (Fin n)).trans (Matrix.ofLinearEquiv ℚ)

theorem matrixEquiv_apply {n : ℕ} (v : Fin n × Fin n → ℚ) (i j : Fin n) :
    matrixEquiv n v i j = v (i, j) := rfl

theorem matrixEquiv_symm_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℚ) (p : Fin n × Fin n) :
    (matrixEquiv n).symm X p = X p.1 p.2 := rfl

theorem conjugationDefect_signFlip (n : ℕ) :
    conjugationDefect (signFlip n) =
      (matrixEquiv n).toLinearMap ∘ₗ (diagonal (adjointCoeff n)).mulVecLin ∘ₗ
        (matrixEquiv n).symm.toLinearMap := by
  refine LinearMap.ext fun X => Matrix.ext fun i j => ?_
  simp only [conjugationDefect, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
    inv_signFlip, Matrix.sub_apply, matrixEquiv_apply, mulVecLin_apply, mulVec_diagonal,
    matrixEquiv_symm_apply]
  rw [signFlip_eq, diagonal_mul, mul_diagonal]
  simp only [adjointCoeff]
  ring

theorem card_adjointCoeff (k : ℕ) :
    Fintype.card {p : Fin (k + 1) × Fin (k + 1) // adjointCoeff (k + 1) p ≠ 0} = 2 * k := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, adjointCoeff, signVector, Fin.val_zero, Fin.val_succ,
    Nat.add_one_ne_zero, ↓reduceIte]
  norm_num
  ring

theorem finrank_range_conjugationDefect (k : ℕ) :
    Module.finrank ℚ (LinearMap.range (conjugationDefect (signFlip (k + 1)))) = 2 * k := by
  rw [conjugationDefect_signFlip, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), LinearEquiv.finrank_map_eq,
    ← card_adjointCoeff, ← rank_diagonal]
  rfl

theorem conjugationConstants : ConjugationConstants := by
  intro n hn
  have hr : rankLength (signFlip n) = 1 / (n : ℝ) := by
    rw [rankLength, rank_signFlip_sub_one hn, Nat.cast_one]
  refine ⟨hr, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, 5 * n = k + 1 := ⟨5 * n - 1, by omega⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (k : ℝ) = 5 * n - 1 := by
    have : ((5 * n : ℕ) : ℝ) = k + 1 := by exact_mod_cast hk
    push_cast at this
    linarith
  rw [hr, adjointLength, hk, finrank_range_conjugationDefect]
  push_cast
  rw [hkr]
  field_simp
  ring

end

end B0187

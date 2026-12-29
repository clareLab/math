module

public import B0189.Pencil.Basic
public import Mathlib.Algebra.Polynomial.Expand

@[expose] public section

namespace B0189.Pencil

open Matrix Polynomial LinearPencil

variable {s : ℕ} {m n m' n' k l k' l' : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
  [Fintype k] [Fintype l]

theorem matrix_map_smul {α β : Type*} [CommSemiring α] [CommSemiring β] (f : α →+* β) (c : α)
    (M : Matrix k' l' α) : (c • M).map f = f c • M.map f := by
  ext i j
  simp [Matrix.map_apply, smul_eq_mul, map_mul]

theorem degenerates_of_eq {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix k' l' ℂ}
    (U : Matrix k' m ℂ) (V : Matrix n l' ℂ) (h : ∀ a, Q a = U * P a * V) : Degenerates P Q := by
  refine ⟨0, U.map Polynomial.C, V.map Polynomial.C, fun _ => 0, fun a => ?_⟩
  rw [h a, pow_zero, one_smul, smul_zero, add_zero,
    Matrix.map_mul, Matrix.map_mul]

theorem degenerates_refl (P : Fin s → Matrix m n ℂ) : Degenerates P P := by
  classical exact degenerates_of_eq 1 1 fun a => by rw [Matrix.one_mul, Matrix.mul_one]

theorem degenerates_submatrix (P : Fin s → Matrix m n ℂ) (f : k' → m) (g : l' → n) :
    Degenerates P fun a => (P a).submatrix f g := by
  classical
  refine degenerates_of_eq (Matrix.of fun i r => if f i = r then (1 : ℂ) else 0)
    (Matrix.of fun r j => if r = g j then (1 : ℂ) else 0) fun a => ?_
  ext i j
  simp [Matrix.mul_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem degenerates_trans {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix k l ℂ}
    {T : Fin s → Matrix k' l' ℂ} (h₁ : Degenerates P Q) (h₂ : Degenerates Q T) :
    Degenerates P T := by
  obtain ⟨h, U, V, R, hR⟩ := h₁
  obtain ⟨h', U', V', R', hR'⟩ := h₂
  set σ : ℂ[X] →+* ℂ[X] := (Polynomial.expand ℂ (h' + 1)).toRingHom
  have hσC : ∀ c : ℂ, σ (Polynomial.C c) = Polynomial.C c := fun c => Polynomial.expand_C _ _
  have hσX : σ (Polynomial.X : ℂ[X]) = (Polynomial.X : ℂ[X]) ^ (h' + 1) := Polynomial.expand_X _
  refine ⟨(h' + 1) * h + h', U' * U.map σ, V.map σ * V',
    fun a => R' a + U' * (R a).map σ * V', fun a => ?_⟩
  have e₁ : U.map σ * (P a).map Polynomial.C * V.map σ =
      ((Polynomial.X : ℂ[X]) ^ (h' + 1)) ^ h • ((Q a).map Polynomial.C +
        (Polynomial.X : ℂ[X]) ^ (h' + 1) • (R a).map σ) := by
    have hP : (P a).map Polynomial.C = ((P a).map Polynomial.C).map σ := by
      rw [Matrix.map_map]
      simp only [Function.comp_def, hσC]
    rw [hP, ← Matrix.map_mul, ← Matrix.map_mul, hR a, matrix_map_smul, Matrix.map_add _ (map_add σ),
      matrix_map_smul, map_pow, hσX, Matrix.map_map]
    simp only [Function.comp_def, hσC]
  calc U' * U.map σ * (P a).map Polynomial.C * (V.map σ * V')
      = U' * (U.map σ * (P a).map Polynomial.C * V.map σ) * V' := by
        simp only [Matrix.mul_assoc]
    _ = ((Polynomial.X : ℂ[X]) ^ (h' + 1)) ^ h • (U' * (Q a).map Polynomial.C * V' +
          (Polynomial.X : ℂ[X]) ^ (h' + 1) • (U' * (R a).map σ * V')) := by
        rw [e₁, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul]
    _ = (Polynomial.X : ℂ[X]) ^ ((h' + 1) * h + h') • ((T a).map Polynomial.C +
          (Polynomial.X : ℂ[X]) • (R' a + U' * (R a).map σ * V')) := by
        rw [hR' a]
        conv_rhs => rw [pow_add, pow_mul]
        generalize ((Polynomial.X : ℂ[X]) ^ (h' + 1) : ℂ[X]) ^ h = c
        rw [pow_succ, mul_smul c, mul_smul ((Polynomial.X : ℂ[X]) ^ h'),
          ← smul_add ((Polynomial.X : ℂ[X]) ^ h'),
          smul_add (Polynomial.X : ℂ[X]), add_assoc]

omit [Fintype k] [Fintype l] in
theorem degenerates_fromBlocks {P : Fin s → Matrix m n ℂ} {Q : Fin s → Matrix k' l' ℂ}
    {P' : Fin s → Matrix m' n' ℂ} {Q' : Fin s → Matrix k l ℂ} (h₁ : Degenerates P Q)
    (h₂ : Degenerates P' Q') :
    Degenerates (fun a => Matrix.fromBlocks (P a) 0 0 (P' a))
      (fun a => Matrix.fromBlocks (Q a) 0 0 (Q' a)) := by
  obtain ⟨h, U, V, R, hR⟩ := h₁
  obtain ⟨h', U', V', R', hR'⟩ := h₂
  refine ⟨h + h', Matrix.fromBlocks ((Polynomial.X : ℂ[X]) ^ h' • U) 0 0
    ((Polynomial.X : ℂ[X]) ^ h • U'),
    Matrix.fromBlocks V 0 0 V', fun a => Matrix.fromBlocks (R a) 0 0 (R' a), fun a => ?_⟩
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_map, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
  simp only [Matrix.map_zero, map_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    smul_zero, Matrix.smul_mul, hR a, hR' a, smul_smul, ← pow_add]
  rw [add_comm h' h]

theorem degenerates_triangular (P₁ : Fin s → Matrix m n ℂ) (P₂ : Fin s → Matrix m n' ℂ)
    (P₃ : Fin s → Matrix m' n' ℂ) [DecidableEq m] [DecidableEq m'] [DecidableEq n]
    [DecidableEq n'] :
    Degenerates (fun a => Matrix.fromBlocks (P₁ a) (P₂ a) 0 (P₃ a))
      (fun a => Matrix.fromBlocks (P₁ a) 0 0 (P₃ a)) := by
  refine ⟨1, Matrix.fromBlocks ((Polynomial.X : ℂ[X]) • 1) 0 0 1,
    Matrix.fromBlocks 1 0 0 ((Polynomial.X : ℂ[X]) • 1),
    fun a => Matrix.fromBlocks 0 ((P₂ a).map Polynomial.C) 0 0, fun a => ?_⟩
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_map, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.fromBlocks_smul]
  simp only [Matrix.map_zero, map_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    smul_zero, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, pow_one]

end B0189.Pencil

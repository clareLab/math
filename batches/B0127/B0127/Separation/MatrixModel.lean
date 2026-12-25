module

public import B0127.Separation.Representation
public import B0127.Ultraproduct.NormalizedTrace
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Reindex

@[expose] public section

namespace B0127

open B0060
open scoped ComplexOrder

section Reindex

variable (X : Type*) [Fintype X] [DecidableEq X]

noncomputable def reindexStarAlgHom : Matrix X X ℂ →⋆ₐ[ℂ] Mat (Fintype.card X) where
  toAlgHom := ((Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin X)).toAlgHom :
    Matrix X X ℂ →ₐ[ℂ] Matrix (Fin (Fintype.card X)) (Fin (Fintype.card X)) ℂ)
  map_star' M := (Matrix.conjTranspose_reindex _ _ M).symm

variable {X}

theorem reindexStarAlgHom_apply (M : Matrix X X ℂ) (i j : Fin (Fintype.card X)) :
    reindexStarAlgHom X M i j =
      M ((Fintype.equivFin X).symm i) ((Fintype.equivFin X).symm j) := rfl

theorem hsNormSq_reindexStarAlgHom (M : Matrix X X ℂ) :
    hsNormSq (reindexStarAlgHom X M) = (∑ x, ∑ y, ‖M y x‖ ^ 2) / Fintype.card X := by
  rw [hsNormSq_eq]
  congr 1
  simp only [reindexStarAlgHom_apply]
  rw [(Fintype.equivFin X).symm.sum_comp
    fun x => ∑ j, ‖M ((Fintype.equivFin X).symm j) x‖ ^ 2]
  exact Finset.sum_congr rfl fun x _ =>
    (Fintype.equivFin X).symm.sum_comp fun y => ‖M y x‖ ^ 2

theorem norm_le_one_of_star_mul_self {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    {x : A} (h : star x * x = 1) : ‖x‖ ≤ 1 := by
  have h1 : ‖(1 : A)‖ ≤ 1 := by
    have h2 := CStarRing.norm_star_mul_self (x := (1 : A))
    rw [star_one, one_mul] at h2
    nlinarith [norm_nonneg (1 : A)]
  have h3 := CStarRing.norm_star_mul_self (x := x)
  rw [h] at h3
  nlinarith [norm_nonneg x]

end Reindex

section PermutationMatrix

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem permMatrixHom_apply_apply (σ : Equiv.Perm X) (y x : X) :
    (Matrix.permMatrixHom σ : Matrix X X ℂ) y x = if y = σ x then 1 else 0 := by
  rw [Matrix.permMatrixHom_apply]
  simp [PEquiv.toMatrix_apply, Equiv.symm_apply_eq]

theorem star_permMatrixHom (σ : Equiv.Perm X) :
    star (Matrix.permMatrixHom σ : Matrix X X ℂ) = Matrix.permMatrixHom σ⁻¹ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.permMatrixHom_apply, Matrix.conjTranspose_permMatrix,
    Matrix.permMatrixHom_apply]

theorem permMatrixHom_sa_sq {σ : Equiv.Perm X} (h : σ * σ = 1) :
    IsSelfAdjoint (Matrix.permMatrixHom σ : Matrix X X ℂ) ∧
      (Matrix.permMatrixHom σ : Matrix X X ℂ) * Matrix.permMatrixHom σ = 1 := by
  have hinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right h
  refine ⟨?_, by rw [← map_mul, h, map_one]⟩
  show star _ = _
  rw [star_permMatrixHom, hinv]

theorem commute_permMatrixHom {σ τ : Equiv.Perm X} (h : σ * τ = τ * σ) :
    Commute (Matrix.permMatrixHom σ : Matrix X X ℂ) (Matrix.permMatrixHom τ) := by
  show _ * _ = _ * _
  rw [← map_mul, ← map_mul, h]

theorem sum_norm_sub_permMatrixHom_le (σ τ : Equiv.Perm X) :
    ∑ x, ∑ y, ‖(Matrix.permMatrixHom σ - Matrix.permMatrixHom τ : Matrix X X ℂ) y x‖ ^ 2 ≤
      2 * ((Finset.univ.filter fun x => ¬ σ x = τ x).card : ℝ) := by
  have hcol : ∀ x, ∑ y, ‖(Matrix.permMatrixHom σ - Matrix.permMatrixHom τ :
      Matrix X X ℂ) y x‖ ^ 2 ≤ if σ x = τ x then 0 else 2 := by
    intro x
    simp only [Matrix.sub_apply, permMatrixHom_apply_apply]
    split_ifs with hx
    · simp [hx]
    · have hterm : ∀ y, ‖(if y = σ x then (1 : ℂ) else 0) - (if y = τ x then 1 else 0)‖ ^ 2 =
          (if y = σ x then (1 : ℝ) else 0) + (if y = τ x then 1 else 0) := by
        intro y
        split_ifs
        · exact absurd (‹y = σ x›.symm.trans ‹y = τ x›) hx
        all_goals norm_num
      rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
  calc ∑ x, ∑ y, ‖(Matrix.permMatrixHom σ - Matrix.permMatrixHom τ : Matrix X X ℂ) y x‖ ^ 2
      ≤ ∑ x, (if σ x = τ x then (0 : ℝ) else 2) := Finset.sum_le_sum fun x _ => hcol x
    _ = 2 * ((Finset.univ.filter fun x => ¬ σ x = τ x).card : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul,
        mul_comm]

end PermutationMatrix

section Model

variable (m : ℕ)

noncomputable def signMatrix : Matrix (Points m × Points m) (Points m × Points m) ℂ :=
  Matrix.diagonal fun x => if x.1.2.1 = 0 then 1 else -1

noncomputable def matRep (v : KBase) : Matrix (Points m × Points m) (Points m × Points m) ℂ :=
  if v = .t then signMatrix m else Matrix.permMatrixHom (permRep m v)

variable {m}

theorem signMatrix_sa_sq : IsSelfAdjoint (signMatrix m) ∧ signMatrix m * signMatrix m = 1 := by
  refine ⟨?_, ?_⟩
  · show star (Matrix.diagonal _) = Matrix.diagonal _
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    simp only [Pi.star_apply]
    split_ifs <;> simp
  · rw [signMatrix, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    split_ifs <;> norm_num

theorem zmod_two_add_one_eq_zero (c : ZMod 2) : c + 1 = 0 ↔ ¬ c = 0 := by
  revert c
  decide

theorem signMatrix_conj : signMatrix m * Matrix.permMatrixHom (permRep m .a) * signMatrix m =
    -Matrix.permMatrixHom (permRep m .a) := by
  ext y x
  rw [signMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply,
    permMatrixHom_apply_apply]
  by_cases h : y = permRep m .a x
  · rw [ite_eq_left h, h]
    obtain ⟨⟨s, v₁, v₂⟩, u'⟩ := x
    simp only [permRep, Equiv.prodCongr_apply, Prod.map, translation_apply, Prod.mk_add_mk,
      add_zero, zmod_two_add_one_eq_zero]
    split_ifs <;> norm_num
  · rw [ite_eq_right h]
    simp

theorem matRep_sa_sq (v : KBase) :
    IsSelfAdjoint (matRep m v) ∧ matRep m v * matRep m v = 1 := by
  by_cases hv : v = .t
  · subst hv
    exact signMatrix_sa_sq
  · rw [matRep, ite_eq_right hv]
    exact permMatrixHom_sa_sq (permRep_sq v)

theorem matRep_of_ne {v : KBase} (hv : v ≠ .t) :
    matRep m v = Matrix.permMatrixHom (permRep m v) := ite_eq_right hv

theorem matRep_lin (l : Fin 4) :
    CommutingTriple (matRep m (linScope l 0)) (matRep m (linScope l 1))
      (matRep m (linScope l 2)) 1 := by
  have ht : ∀ i, linScope l i ≠ .t := by
    intro i
    fin_cases l <;> fin_cases i <;> simp [linScope]
  obtain ⟨h1, h2, h3, h4⟩ := permRep_lin (m := m) l
  rw [matRep_of_ne (ht 0), matRep_of_ne (ht 1), matRep_of_ne (ht 2)]
  exact ⟨commute_permMatrixHom h1, commute_permMatrixHom h2, commute_permMatrixHom h3,
    by rw [← map_mul, ← map_mul, h4, map_one]⟩

theorem matRep_conj (κ : Fin 11) (h10 : κ ≠ 10) :
    matRep m (conjI κ) * matRep m (conjJ κ) * matRep m (conjI κ) = signedK (matRep m) κ := by
  by_cases h4 : κ = 4
  · subst h4
    rw [signedK, ite_eq_left rfl]
    show matRep m .t * matRep m .a * matRep m .t = -matRep m .a
    rw [matRep, ite_eq_left rfl, matRep_of_ne (v := .a) (by decide)]
    exact signMatrix_conj
  · have ht : ∀ v ∈ [conjI κ, conjJ κ, conjK κ], v ≠ .t := by
      fin_cases κ <;> simp_all [conjI, conjJ, conjK]
    rw [signedK, ite_eq_right h4, matRep_of_ne (ht (conjI κ) (by simp)),
      matRep_of_ne (ht (conjJ κ) (by simp)), matRep_of_ne (ht (conjK κ) (by simp)), ← map_mul,
      ← map_mul, permRep_conj κ h4 h10]

theorem matRep_comm (κ : Fin 11) : Commute (matRep m (conjJ κ)) (matRep m (conjK κ)) := by
  have ht : conjJ κ ≠ .t ∧ conjK κ ≠ .t := by
    fin_cases κ <;> simp [conjJ, conjK]
  rw [matRep_of_ne ht.1, matRep_of_ne ht.2]
  exact commute_permMatrixHom (permRep_comm κ)

theorem matRep_k11 :
    matRep m .h₁ * matRep m .q * matRep m .h₁ - matRep m .w =
      Matrix.permMatrixHom (permRep m .h₁ * permRep m .q * permRep m .h₁) -
        Matrix.permMatrixHom (permRep m .w) := by
  rw [matRep_of_ne (v := .h₁) (by decide), matRep_of_ne (v := .q) (by decide),
    matRep_of_ne (v := .w) (by decide), map_mul, map_mul]

theorem hsNormSq_k11_le :
    hsNormSq (reindexStarAlgHom _ (matRep m .h₁ * matRep m .q * matRep m .h₁ - matRep m .w)) ≤
      2 / ((m : ℝ) + 1) := by
  rw [matRep_k11, hsNormSq_reindexStarAlgHom, Fintype.card_prod, Nat.cast_mul]
  have h1 := sum_norm_sub_permMatrixHom_le (permRep m .h₁ * permRep m .q * permRep m .h₁)
    (permRep m .w)
  have h2 : ((Finset.univ.filter fun x : Points m × Points m =>
      (permRep m .h₁ * permRep m .q * permRep m .h₁) x ≠ permRep m .w x).card : ℝ) ≤
        2 * 2 * (Fintype.card (Points m) : ℝ) := by exact_mod_cast card_k11_le
  have hP : (Fintype.card (Points m) : ℝ) = 4 * (2 * m + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card]
    push_cast
    ring
  rw [hP] at h2 ⊢
  have hS := h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2))
  have h0 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  calc _ ≤ 2 * (2 * 2 * (4 * (2 * (m : ℝ) + 1))) / (4 * (2 * m + 1) * (4 * (2 * m + 1))) :=
        div_le_div_of_nonneg_right hS (by positivity)
    _ = 2 / (2 * m + 1) := by
        rw [div_eq_div_iff (by positivity) h0]
        ring
    _ ≤ 2 / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) m])

end Model

end B0127

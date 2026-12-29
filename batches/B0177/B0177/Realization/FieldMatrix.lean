module

public import B0177.PositivePrimitive.Calculus
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public noncomputable section

namespace B0177

open Matrix

universe u v

section Factorization

variable {K : Type u} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

theorem exists_rank_factorization (D : Matrix ι κ K) :
    ∃ (B : Matrix ι (Fin D.rank) K) (C : Matrix (Fin D.rank) κ K) (B' : Matrix (Fin D.rank) ι K)
      (C' : Matrix κ (Fin D.rank) K), D = B * C ∧ B' * B = 1 ∧ C * C' = 1 := by
  set f := Matrix.toLin' D
  have hV : Module.finrank K (LinearMap.range f) = D.rank := by
    rw [Matrix.rank, ← Matrix.toLin'_apply']
  let e : LinearMap.range f ≃ₗ[K] (Fin D.rank → K) :=
    (Module.finBasisOfFinrankEq K (LinearMap.range f) hV).equivFun
  let i : (Fin D.rank → K) →ₗ[K] (ι → K) := (LinearMap.range f).subtype ∘ₗ e.symm.toLinearMap
  let p : (κ → K) →ₗ[K] (Fin D.rank → K) := e.toLinearMap ∘ₗ f.rangeRestrict
  have hf : f = i ∘ₗ p := by
    ext x
    simp [i, p]
  have hi : LinearMap.ker i = ⊥ :=
    LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp e.symm.injective)
  have hp : LinearMap.range p = ⊤ :=
    LinearMap.range_eq_top.2 (e.surjective.comp f.surjective_rangeRestrict)
  obtain ⟨g, hg⟩ := i.exists_leftInverse_of_injective hi
  obtain ⟨g', hg'⟩ := p.exists_rightInverse_of_surjective hp
  refine ⟨LinearMap.toMatrix' i, LinearMap.toMatrix' p, LinearMap.toMatrix' g,
    LinearMap.toMatrix' g', ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← hf, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, hg', LinearMap.toMatrix'_id]

end Factorization

namespace SylvesterRank

variable {A : Type u} [Ring A] (r : SylvesterRank A)

theorem rankOn_mul_mul_of_inverses {ι κ γ δ : Type*} [Fintype ι] [Fintype κ] [Fintype γ]
    [DecidableEq γ] [DecidableEq δ]
    [Fintype δ] (B : Matrix ι γ A) (Y : Matrix γ δ A) (C : Matrix δ κ A) (B' : Matrix γ ι A)
    (C' : Matrix κ δ A) (hB : B' * B = 1) (hC : C * C' = 1) :
    r.rankOn (B * Y * C) = r.rankOn Y := by
  refine le_antisymm ((r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)) ?_
  have h : Y = B' * (B * Y * C) * C' := by
    rw [Matrix.mul_assoc B' (B * Y * C) C', Matrix.mul_assoc (B * Y) C C', hC, Matrix.mul_one,
      ← Matrix.mul_assoc, hB, Matrix.one_mul]
  calc r.rankOn Y = r.rankOn (B' * (B * Y * C) * C') := by rw [← h]
    _ ≤ r.rankOn (B * Y * C) := (r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)

variable {K : Type v} [Field K] [Algebra K A]

theorem rankOn_map_algebraMap {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (D : Matrix ι κ K) : r.rankOn (D.map (algebraMap K A)) = D.rank := by
  obtain ⟨B, C, B', C', hD, hB, hC⟩ := exists_rank_factorization D
  have hB' : B'.map (algebraMap K A) * B.map (algebraMap K A) = 1 := by
    rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hC' : C.map (algebraMap K A) * C'.map (algebraMap K A) = 1 := by
    rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)]
  have h := r.rankOn_mul_mul_of_inverses (B.map (algebraMap K A)) 1 (C.map (algebraMap K A))
    _ _ hB' hC'
  rw [Matrix.mul_one, ← Matrix.map_mul, ← hD, r.rankOn_one, Fintype.card_fin] at h
  exact h

theorem rankOn_diagonal_const (x : A) (h : ℕ) :
    r.rankOn (Matrix.diagonal fun _ : Fin h => x) = h * r.rankOf x := by
  induction h with
  | zero =>
    have h0 : (Matrix.diagonal fun _ : Fin 0 => x) = 0 := Matrix.ext fun i _ => i.elim0
    rw [h0, r.rankOn_zero]
    simp
  | succ h ih =>
    have e : (Matrix.diagonal fun _ : Fin (h + 1) => x) =
        directSum (Matrix.diagonal fun _ : Fin h => x) (Matrix.of fun _ _ => x : RM A 1 1) := by
      have h1 : (Matrix.of fun _ _ => x : RM A 1 1) = Matrix.diagonal fun _ => x := by
        ext i j
        rw [Subsingleton.elim i j]
        simp
      rw [h1, directSum, fromBlocks_diagonal, submatrix_diagonal_equiv]
      congr 1
      ext k
      obtain ⟨k, rfl⟩ := finSumFinEquiv.surjective k
      cases k <;> simp
    rw [r.rankOn_fin, e, r.rank_directSum, ← r.rankOn_fin, ih]
    push_cast
    rw [SylvesterRank.rankOf]
    ring

theorem rankOn_map_algebraMap_mul_diagonal {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (H : Matrix ι κ K) (x : A) :
    r.rankOn (H.map (algebraMap K A) * Matrix.diagonal fun _ => x) = H.rank * r.rankOf x := by
  obtain ⟨B, C, B', C', hD, hB, hC⟩ := exists_rank_factorization H
  have hB' : B'.map (algebraMap K A) * B.map (algebraMap K A) = 1 := by
    rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hC' : C.map (algebraMap K A) * C'.map (algebraMap K A) = 1 := by
    rw [← Matrix.map_mul, hC, Matrix.map_one _ (map_zero _) (map_one _)]
  have hcomm : C.map (algebraMap K A) * Matrix.diagonal (fun _ => x) =
      Matrix.diagonal (fun _ => x) * C.map (algebraMap K A) := by
    ext i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, Algebra.commutes]
  conv_lhs => rw [hD, Matrix.map_mul, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  rw [r.rankOn_mul_mul_of_inverses _ _ _ _ _ hB' hC', rankOn_diagonal_const]

end SylvesterRank

end B0177

module

public import B0205.GroupRing.TwistedArray
public import B0205.GroupRing.PGroupFlag
public import Mathlib.Algebra.CharP.Defs

@[expose] public noncomputable section

namespace B0205.GroupRing

open Matrix MonoidAlgebra B0194
open scoped Classical

universe u v w

section Triangular

variable {R : Type*} [Ring R] (s : SylvesterRank R) {m n : ℕ}

theorem le_rankOf_blockTriangular (A : Mat R m n) : ∀ (N : ℕ)
    (X : Matrix (Fin m × Fin N) (Fin n × Fin N) R),
    (∀ i j a b, b < a → X (i, a) (j, b) = 0) → (∀ i j a, X (i, a) (j, a) = A i j) →
      N * s.rank A ≤ s.rankOf X
  | 0, X, _, _ => by simpa using rankOf_nonneg s X
  | N + 1, X, h0, h1 => by
    let e : Fin m × Fin (N + 1) ≃ (Fin m × Fin N) ⊕ (Fin m × Fin 1) :=
      (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans (Equiv.prodSumDistrib _ _ _)
    let e' : Fin n × Fin (N + 1) ≃ (Fin n × Fin N) ⊕ (Fin n × Fin 1) :=
      (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans (Equiv.prodSumDistrib _ _ _)
    let Y := X.submatrix e.symm e'.symm
    have h21 : Y.toBlocks₂₁ = 0 := by
      refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
      change X (i, Fin.natAdd N a) (j, Fin.castAdd 1 b) = 0
      refine h0 i j _ _ (Fin.lt_def.mpr ?_)
      change (b : ℕ) < N + a
      have hb := b.isLt
      omega
    have h11 : (N : ℝ) * s.rank A ≤ s.rankOf Y.toBlocks₁₁ := by
      refine le_rankOf_blockTriangular A N Y.toBlocks₁₁ (fun i j a b h => ?_) (fun i j a => ?_)
      · change X (i, Fin.castAdd 1 a) (j, Fin.castAdd 1 b) = 0
        exact h0 i j _ _ (Fin.lt_def.mpr (Fin.lt_def.mp h))
      · change X (i, Fin.castAdd 1 a) (j, Fin.castAdd 1 a) = A i j
        exact h1 i j _
    have h22 : Y.toBlocks₂₂ = A.submatrix (Equiv.prodUnique (Fin m) (Fin 1))
        (Equiv.prodUnique (Fin n) (Fin 1)) := by
      refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
      have ha : a = b := Subsingleton.elim a b
      subst ha
      change X (i, Fin.natAdd N a) (j, Fin.natAdd N a) = A i j
      exact h1 i j _
    have hb := s.rankOf_le_fromBlocks Y.toBlocks₁₁ Y.toBlocks₁₂ Y.toBlocks₂₂
    rw [← h21, fromBlocks_toBlocks, s.rankOf_submatrix_equiv, h22, s.rankOf_submatrix_equiv,
      s.rankOf_fin] at hb
    push_cast
    linarith

theorem le_rankOf_of_unitriangular {Q : Type*} [Fintype Q] {N : ℕ} (A : Mat R m n)
    (eQ : Q ≃ Fin N) (X : Matrix (Fin m × Q) (Fin n × Q) R)
    (h0 : ∀ i j a b, eQ b < eQ a → X (i, a) (j, b) = 0) (h1 : ∀ i j a, X (i, a) (j, a) = A i j) :
    N * s.rank A ≤ s.rankOf X := by
  have h := le_rankOf_blockTriangular s A N
    (X.submatrix (Equiv.prodCongr (Equiv.refl _) eQ.symm) (Equiv.prodCongr (Equiv.refl _) eQ.symm))
    (fun i j a b hab => h0 i j _ _ (by simpa using hab)) (fun i j a => h1 i j _)
  rwa [s.rankOf_submatrix_equiv] at h

end Triangular

theorem pGroup_twist_domination : Statements.PGroupTwistDomination.{u, v, w} := by
  intro G E Q _ _ _ _ p _ _ hQ π s m n A
  obtain ⟨T, T', h1, h2, hU⟩ := exists_unitriangular_conjugate hQ
  let κ : ZMod p →+* MonoidAlgebra E G := singleOneRingHom.comp (ZMod.castHom (dvd_refl p) E)
  have hκ (z : ZMod p) (y : MonoidAlgebra E G) : Commute (κ z) y := by
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact Nat.cast_commute _ _
  let Tk := T.map κ
  let Tk' := T'.map κ
  have k1 : Tk' * Tk = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero κ) (map_one κ)]
  have k2 : Tk * Tk' = 1 := by
    rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero κ) (map_one κ)]
  let c : MonoidAlgebra E G → Matrix Q Q (MonoidAlgebra E G) := fun x =>
    Tk' * diagonalTwist π x * Tk
  have hcA : A.map c =
      (diagonal fun _ => Tk') * A.map (diagonalTwist π) * (diagonal fun _ => Tk) := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal, diagonal_mul]
    rfl
  have hAc : A.map (diagonalTwist π) =
      (diagonal fun _ => Tk) * A.map c * (diagonal fun _ => Tk') := by
    refine Matrix.ext fun i j => ?_
    rw [mul_diagonal, diagonal_mul]
    change _ = Tk * (Tk' * diagonalTwist π (A i j) * Tk) * Tk'
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k2, Matrix.one_mul, Matrix.mul_assoc, k2,
      Matrix.mul_one]
    rfl
  have hr : (s.amplification Q).rank (A.map c) =
      (s.amplification Q).rank (A.map (diagonalTwist π)) := by
    refine le_antisymm ?_ ?_
    · rw [hcA]
      exact ((s.amplification Q).rank_mul_le_left _ _).trans
        ((s.amplification Q).rank_mul_le_right _ _)
    · rw [hAc]
      exact ((s.amplification Q).rank_mul_le_left _ _).trans
        ((s.amplification Q).rank_mul_le_right _ _)
  have hcomm (M : Matrix Q Q (ZMod p)) (y : MonoidAlgebra E G) :
      M.map κ * scalar Q y = scalar Q y * M.map κ := by
    refine Matrix.ext fun a b => ?_
    rw [scalar_apply, mul_diagonal, diagonal_mul, Matrix.map_apply]
    exact (hκ _ _).eq
  have hD (g : G) (a : E) : diagonalTwist π (MonoidAlgebra.single g a) =
      scalar Q (MonoidAlgebra.single g a) * (permutationMatrix (ZMod p) (π g)).map κ := by
    refine Matrix.ext fun x y => ?_
    rw [diagonalTwist_single, scalar_apply, diagonal_mul, Matrix.map_apply, permutationMatrix,
      Matrix.of_apply, apply_ite κ, map_one, map_zero, mul_ite, mul_one, mul_zero]
  have hcx (x : MonoidAlgebra E G) (a b : Q) :
      (Fintype.equivFin Q b < Fintype.equivFin Q a → c x a b = 0) ∧ c x a a = x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [c]
    | add x y hx hy =>
      have he : c (x + y) = c x + c y := by
        simp only [c, map_add, Matrix.mul_add, Matrix.add_mul]
      rw [he, Matrix.add_apply, Matrix.add_apply, hy.2, hx.2]
      exact ⟨fun h => by rw [hx.1 h, hy.1 h, add_zero], rfl⟩
    | single g r =>
      have he : c (MonoidAlgebra.single g r) = scalar Q (MonoidAlgebra.single g r) *
          (T' * permutationMatrix (ZMod p) (π g) * T).map κ := by
        change T'.map κ * diagonalTwist π (MonoidAlgebra.single g r) * T.map κ = _
        rw [hD, ← Matrix.mul_assoc, hcomm T', Matrix.mul_assoc, Matrix.mul_assoc]
        congr 1
        rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
      rw [he, scalar_apply, diagonal_mul, diagonal_mul, Matrix.map_apply, Matrix.map_apply]
      refine ⟨fun h => ?_, ?_⟩
      · rw [(hU (π g) a b).1 h, map_zero, mul_zero]
      · rw [(hU (π g) a a).2, map_one, mul_one]
  have key := le_rankOf_of_unitriangular s A (Fintype.equivFin Q)
    (SylvesterRank.flatten (A.map c)) (fun i j a b h => (hcx (A i j) a b).1 h)
    (fun i j a => (hcx (A i j) a a).2)
  rw [← twistRank_rank]
  change s.rank A ≤ (s.amplification Q).rank (A.map (diagonalTwist π))
  rw [← hr]
  change s.rank A ≤ s.rankOf (SylvesterRank.flatten (A.map c)) / Fintype.card Q
  rw [le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  linarith

end B0205.GroupRing

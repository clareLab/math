module

public import B0194.Rank.ProjectiveFactorization

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u v w

variable {R : Type u} {D : Type v} {L : Type w} [Ring R] [Ring D] [Ring L]
  {i : R →+* L} {φ : R →+* D} {f : L →+* D}
  {α β γ δ : Type} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]

omit [DecidableEq γ] [DecidableEq δ] in
theorem SylvesterRank.eq_zero_of_rankOf (ρ : SylvesterRank D)
    (hρ : ∀ m n (A : Mat D m n), ρ.rank A = 0 → A = 0)
    (M : Matrix γ δ D) (hz : ρ.rankOf M = 0) : M = 0 := by
  have he := hρ _ _ _ hz
  have he' := congrArg (fun N => Matrix.submatrix N (Fintype.equivFin γ)
    (Fintype.equivFin δ)) he
  simpa [Matrix.submatrix_submatrix] using he'

theorem IsMatrixLocalization.projective_schur (h : IsMatrixLocalization.{u,v,w,w} φ i)
    (hf : f.comp i = φ) (ρ : SylvesterRank D)
    (hρ : ∀ m n (A : Mat D m n), ρ.rank A = 0 → A = 0)
    (E : Matrix δ δ L) (X : Matrix γ δ L) (Y : Matrix δ γ L) (V : Matrix γ γ L)
    (he : E * E = E) (hx : X * E = X) (hy : E * Y = Y)
    (hu : X * Y * V = 1) (hv : V * (X * Y) = 1)
    (hr : ρ.rankOf (E.map f) ≤ Fintype.card γ)
    (B : Matrix α δ L) (C : Matrix δ β L) (hb : B * E = B) :
    B * C = B * Y * V * (X * C) := by
  let r := ρ.comap f
  have hh := r.rankOf_projective_difference he hx hy hu hv
  have hz : r.rankOf (E - Y * V * X) = 0 := by
    have hl : r.rankOf E ≤ Fintype.card γ := hr
    have hn : 0 ≤ r.rankOf (E - Y * V * X) := r.rank_nonneg _
    linarith
  have heq : E = Y * V * X := sub_eq_zero.mp
    (h.idempotent_eq_zero hf _ (projective_difference_idempotent he hx hy hv)
      (ρ.eq_zero_of_rankOf hρ _ hz))
  rw [← Matrix.mul_assoc (B * Y * V), Matrix.mul_assoc B Y V, Matrix.mul_assoc B, ← heq, hb]

def sumInclusion (α γ η : Type) : γ ⊕ η → (α ⊕ γ) ⊕ η :=
  Sum.map Sum.inr id

theorem IsMatrixLocalization.stable_schur (h : IsMatrixLocalization.{u,v,w,w} φ i)
    (hf : f.comp i = φ) (ρ : SylvesterRank D)
    (hρ : ∀ m n (A : Mat D m n), ρ.rank A = 0 → A = 0)
    (A : Matrix α β L) (B : Matrix α γ L) (C : Matrix γ β L) (U V : Matrix γ γ L)
    (hu : U * V = 1) (hv : V * U = 1)
    {d : ℕ} (E : Matrix δ δ L)
    (X : Matrix ((α ⊕ γ) ⊕ Fin d) δ L) (Y : Matrix δ ((β ⊕ γ) ⊕ Fin d) L)
    (he : E * E = E) (hx : X * E = X) (hy : E * Y = Y)
    (hm : fromBlocks (fromBlocks A B C U) 0 0 (1 : Mat L d d) = X * Y)
    (hr : ρ.rankOf (E.map f) ≤ (Fintype.card γ : ℝ) + d) : A = B * V * C := by
  let j := sumInclusion α γ (Fin d)
  let k := sumInclusion β γ (Fin d)
  let a : α → (α ⊕ γ) ⊕ Fin d := fun x => .inl (.inl x)
  let b : β → (β ⊕ γ) ⊕ Fin d := fun x => .inl (.inl x)
  let T := fromBlocks (fromBlocks A B C U) 0 0 (1 : Mat L d d)
  have hh {ι κ : Type} (p : ι → _) (q : κ → _) :
      X.submatrix p id * Y.submatrix id q = T.submatrix p q := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, ← hm]
  have hX {ι : Type} (p : ι → _) : X.submatrix p id * E = X.submatrix p id := by
    calc
      _ = (X * E).submatrix p id := by
        rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
      _ = _ := by rw [hx]
  have hY : E * Y.submatrix id k = Y.submatrix id k := by
    have hh' := congrArg (fun N => Matrix.submatrix N id k) hy
    simpa only [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id]
      using hh'
  have hu' : X.submatrix j id * Y.submatrix id k = fromBlocks U 0 0 (1 : Mat L d d) := by
    rw [hh]
    ext (x | x) (y | y) <;> rfl
  have hB : T.submatrix a k = fromCols B 0 := by ext x (y | y) <;> rfl
  have hC : T.submatrix j b = fromRows C 0 := by ext (x | x) y <;> rfl
  have ht := h.projective_schur hf ρ hρ E _ _ (fromBlocks V 0 0 (1 : Mat L d d))
    he (hX j) hY (by rw [hu']; simp [fromBlocks_multiply, hu])
    (by rw [hu']; simp [fromBlocks_multiply, hv])
    (by simpa using hr) _ (Y.submatrix id b) (hX a)
  rw [hh, hh, hh, hB, hC, fromCols_mul_fromBlocks, fromCols_mul_fromRows] at ht
  change T.submatrix a b = _
  simpa only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] using ht

end B0194

module

public import B0194.Rank.LocalizationUnits
public import B0194.Rank.RelativeMaximality

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u v w

section

variable {L α β : Type*} [Ring L] [Fintype α] [Fintype β]
  {E : Matrix α α L} {X : Matrix β α L} {Y : Matrix α β L}
  {V : Matrix β β L}

theorem projective_difference_idempotent [DecidableEq β]
    (he : E * E = E) (hx : X * E = X)
    (hy : E * Y = Y) (hv : V * (X * Y) = 1) :
    (E - Y * V * X) * (E - Y * V * X) = E - Y * V * X := by
  have ha : E * (Y * V * X) = Y * V * X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hy]
  have hb : Y * V * X * E = Y * V * X := by rw [Matrix.mul_assoc, hx]
  have hc : Y * V * X * (Y * V * X) = Y * V * X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y V X,
      Matrix.mul_assoc Y (V * X) Y, Matrix.mul_assoc V, hv, Matrix.mul_one,
      Matrix.mul_assoc Y V X]
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, he, ha, hb, hc, sub_self, sub_zero]

theorem SylvesterRank.rankOf_projective_difference [DecidableEq α] [DecidableEq β]
    (r : SylvesterRank L) (he : E * E = E) (hx : X * E = X)
    (hy : E * Y = Y) (hu : X * Y * V = 1) (hv : V * (X * Y) = 1) :
    r.rankOf (E - Y * V * X) + Fintype.card β ≤ r.rankOf E := by
  let P := fromRows E X
  let Q := fromCols E Y
  have hh : P * E * Q = fromBlocks E Y X (X * Y) := by
    unfold P Q
    rw [fromRows_mul, he, hx, fromRows_mul, Matrix.mul_fromCols, Matrix.mul_fromCols,
      he, hx, hy, fromRows_fromCols_eq_fromBlocks]
  rw [← r.rankOf_schur E Y X (X * Y) V hu hv, ← hh]
  exact (r.rankOf_mul_le_left _ _).trans (r.rankOf_mul_le_right _ _)

end

theorem localizationProjectiveFactorization :
    Statements.LocalizationProjectiveFactorization.{u,v,w} := by
  intro R D L _ _ _ φ i h f hf ρ hρ k n E X Y V he hx hy hu hv hr
  have hh := (ρ.comap f).rankOf_projective_difference he hx hy hu hv
  rw [SylvesterRank.rankOf_fin, SylvesterRank.rankOf_fin, Fintype.card_fin] at hh
  have hz : (ρ.comap f).rank (E - Y * V * X) = 0 := by
    have hle : (ρ.comap f).rank E ≤ n := hr
    exact le_antisymm (by linarith) ((ρ.comap f).rank_nonneg _)
  have heq : E = Y * V * X := sub_eq_zero.mp
    (h.idempotent_eq_zero hf _ (projective_difference_idempotent he hx hy hv)
      (hρ _ _ _ hz))
  refine ⟨heq, ?_⟩
  intro a b B C hb _
  rw [← Matrix.mul_assoc (B * Y * V), Matrix.mul_assoc B Y V, Matrix.mul_assoc B,
    ← heq, hb, sub_self]

end B0194

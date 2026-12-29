module

public import B0189.MagicSquare.Coordinates
public import B0189.MagicSquare.Dimension
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0189.MagicSquare

variable {R : Type} [Ring R] {p q : Fin 3 → Outcome → R} {L : R}

structure IsClique (d : IdempotentDimension R) (t : ℝ) (F : R) (r : Outcome → R) : Prop where
  idempotent : ∀ i, r i * r i = r i
  dimension : ∀ i, d.dim (r i) = t
  disjoint : ∀ i j, i ≠ j → r i * r j = 0
  left : ∀ i, F * r i = 0
  right : ∀ i, r i * F = 0

theorem IsClique.context {d : IdempotentDimension R} {t : ℝ} {F : R} {r : Outcome → R}
    (h : IsClique d t F r) (hd : d.dim 1 = 5 * t) (hf : F * F = F) (ht : d.dim F = t) :
    IsContext r (1 - F) := by
  constructor
  · obtain ⟨hp, he⟩ := d.sum Finset.univ r h.idempotent h.disjoint
    have hl : F * (∑ i, r i) = 0 := by simp [Finset.mul_sum, h.left]
    have hr : (∑ i, r i) * F = 0 := by simp [Finset.sum_mul, h.right]
    apply eq_sub_iff_add_eq.mpr
    apply d.eq_one
    · simp [add_mul, mul_add, hp, hf, hl, hr]
    · have hcard : Fintype.card Outcome = 4 := by decide
      rw [d.add hp hf hr hl, he, ht, hd]
      simp only [h.dimension, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      ring
  · intro i j
    split
    · subst j
      exact h.idempotent i
    · exact h.disjoint i j ‹_›

theorem isSquare_of_cliques {d : IdempotentDimension R} {t : ℝ} {F : R}
    (hd : d.dim 1 = 5 * t) (hf : F * F = F) (ht : d.dim F = t)
    (hr : ∀ i, IsClique d t F (p i)) (hc : ∀ j, IsClique d t F (q j))
    (hz : ∀ i j x y, rowBit j x ≠ columnBit i j y → p i x * q j y = 0) :
    IsSquare p q (1 - F) :=
  ⟨fun i => (hr i).context hd hf ht, fun j => (hc j).context hd hf ht, hz⟩

structure IsGraphIdempotent (P Q S X Y : R) : Prop where
  left : P * X = X
  right : X * Q = X
  inverse_left : Q * Y = Y
  inverse_right : Y * P = Y
  mul : X * Y = P
  inverse_mul : Y * X = Q
  factor : (X + Q) * (Y + Q) = S + S

theorem isGraphIdempotent_of_swap {P Q S E : R}
    (hp : P * P = P) (hq : Q * Q = Q) (he : E * E = 1)
    (ha : E * P * E = Q) (hb : E * Q * E = P)
    (hs : S + S = P + Q + E * (P + Q)) : IsGraphIdempotent P Q S (E * Q) (E * P) := by
  have hx : P * E = E * Q := by rw [← hb, mul_assoc (E * Q), he, mul_one]
  have hy : Q * E = E * P := by rw [← ha, mul_assoc (E * P), he, mul_one]
  constructor
  · rw [← mul_assoc, hx, mul_assoc, hq]
  · rw [mul_assoc, hq]
  · rw [← mul_assoc, hy, mul_assoc, hp]
  · rw [mul_assoc, hp]
  · rw [← mul_assoc, hb, hp]
  · rw [← mul_assoc, ha, hq]
  · rw [add_mul, mul_add, mul_add, ← mul_assoc, hb, hp, mul_assoc, hq,
      ← mul_assoc Q, hy, mul_assoc, hp, hs, mul_add]
    abel

theorem IsSquare.graph [Algebra ℂ R] (h : IsSquare p q L) :
    ∃ X Y : R, IsGraphIdempotent (p 0 (false, false)) (p 0 (true, false))
      (q 1 (false, false)) X Y := by
  obtain ⟨ha, hb⟩ := h.interchange
  exact ⟨_, _, isGraphIdempotent_of_swap
    (by simp [(h.row 0).mul]) (by simp [(h.row 0).mul])
    ((h.row 1).sign_sq Prod.snd) ha hb h.joint⟩

end B0189.MagicSquare

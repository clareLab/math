module

public import B0060.Basic.Projections
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace B0060

section Parity

variable {R : Type*} [Ring R]

theorem sub_mul_sub_of_add_eq_one {e f : R} (he : e * e = e) (hs : e + f = 1) :
    (e - f) * (e - f) = 1 := by
  have hf : f = 1 - e := eq_sub_of_add_eq' hs
  subst hf
  have key : (e - (1 - e)) * (e - (1 - e)) = 4 * (e * e) - 4 * e + 1 := by noncomm_ring
  rw [key, he, sub_self, zero_add]

theorem prod_sub_of_parity (e : Fin 3 → Bool → R) (hs : ∀ k, e k false + e k true = 1)
    (c : Bool) (hz : ∀ a b d : Bool, (a ^^ b ^^ d) ≠ c → e 0 a * (e 1 b * e 2 d) = 0) :
    (e 0 false - e 0 true) * (e 1 false - e 1 true) * (e 2 false - e 2 true) =
      if c then -1 else 1 := by
  have h1 : (1 : R) =
      (e 0 false + e 0 true) * ((e 1 false + e 1 true) * (e 2 false + e 2 true)) := by
    rw [hs, hs, hs, one_mul, one_mul]
  have key : (e 0 false - e 0 true) * (e 1 false - e 1 true) * (e 2 false - e 2 true) =
      (e 0 false + e 0 true) * ((e 1 false + e 1 true) * (e 2 false + e 2 true)) -
        2 * (e 0 false * (e 1 false * e 2 true) + e 0 false * (e 1 true * e 2 false) +
          e 0 true * (e 1 false * e 2 false) + e 0 true * (e 1 true * e 2 true)) := by
    noncomm_ring
  have key' : (e 0 false - e 0 true) * (e 1 false - e 1 true) * (e 2 false - e 2 true) =
      -((e 0 false + e 0 true) * ((e 1 false + e 1 true) * (e 2 false + e 2 true))) +
        2 * (e 0 false * (e 1 false * e 2 false) + e 0 false * (e 1 true * e 2 true) +
          e 0 true * (e 1 false * e 2 true) + e 0 true * (e 1 true * e 2 false)) := by
    noncomm_ring
  cases c
  · rw [key, ← h1, hz false false true (by decide), hz false true false (by decide),
      hz true false false (by decide), hz true true true (by decide)]
    simp
  · rw [key', ← h1, hz false false false (by decide), hz false true true (by decide),
      hz true false true (by decide), hz true true false (by decide)]
    simp

variable [Algebra ℂ R]

noncomputable def sgn (b : Bool) : ℂ := if b then -1 else 1

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

theorem star_sgn (b : Bool) : star (sgn b) = sgn b := by
  cases b <;> simp [sgn]

noncomputable def halfProj (Y : R) (b : Bool) : R :=
  (2 : ℂ)⁻¹ • (1 + sgn b • Y)

theorem halfProj_add (Y : R) : halfProj Y false + halfProj Y true = 1 := by
  have h : (1 + sgn false • Y) + (1 + sgn true • Y) = (2 : ℂ) • (1 : R) := by
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, one_smul, neg_smul, two_smul]
    abel
  rw [halfProj, halfProj, ← smul_add, h, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

theorem halfProj_idem {Y : R} (hY : Y * Y = 1) (b : Bool) :
    halfProj Y b * halfProj Y b = halfProj Y b := by
  have h : (1 + sgn b • Y) * (1 + sgn b • Y) = (2 : ℂ) • (1 + sgn b • Y) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, hY, sgn_mul_self,
      one_smul, two_smul]
    abel
  rw [halfProj, smul_mul_smul_comm, h, smul_smul]
  congr 1
  norm_num

theorem halfProj_isSelfAdjoint [StarRing R] [StarModule ℂ R] {Y : R} (hY : IsSelfAdjoint Y)
    (b : Bool) : IsSelfAdjoint (halfProj Y b) := by
  have h2 : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  show star (halfProj Y b) = halfProj Y b
  rw [halfProj, star_smul, star_add, star_one, star_smul, hY.star_eq, star_sgn, h2]

theorem halfProj_proj [StarRing R] [StarModule ℂ R] {Y : R} (hY : IsSelfAdjoint Y)
    (hY2 : Y * Y = 1) (b : Bool) : IsStarProjection (halfProj Y b) :=
  ⟨halfProj_idem hY2 b, halfProj_isSelfAdjoint hY b⟩

theorem halfProj_mul {Y : R} (hY2 : Y * Y = 1) (b : Bool) :
    halfProj Y b * Y = sgn b • halfProj Y b := by
  have h : (1 + sgn b • Y) * Y = sgn b • (1 + sgn b • Y) := by
    rw [add_mul, one_mul, smul_mul_assoc, hY2, smul_add, smul_smul, sgn_mul_self, one_smul,
      add_comm]
  rw [halfProj, smul_mul_assoc, h, smul_comm]

theorem mul_halfProj (X Y : R) (b : Bool) :
    X * halfProj Y b = (2 : ℂ)⁻¹ • (X + sgn b • (X * Y)) := by
  rw [halfProj, mul_smul_comm, mul_add, mul_one, mul_smul_comm]

theorem halfProj_commute {Y Z : R} (h : Commute Y Z) (b : Bool) : Commute (halfProj Y b) Z :=
  ((Commute.one_left Z).add_left (h.smul_left _)).smul_left _

theorem halfProj_commute_halfProj {Y Z : R} (h : Commute Y Z) (b b' : Bool) :
    Commute (halfProj Y b) (halfProj Z b') :=
  (halfProj_commute (halfProj_commute h b).symm b').symm

theorem sgn_parity (a b d c : Bool) (ht : (a ^^ b ^^ d) ≠ c) :
    sgn d * (sgn c * sgn b * sgn a) = -1 := by
  revert ht
  cases a <;> cases b <;> cases c <;> cases d <;> simp [sgn]

theorem halfProj_prod_eq_zero (Y : Fin 3 → R) (hc : ∀ k l, Commute (Y k) (Y l))
    (hY2 : ∀ k, Y k * Y k = 1) (c : Bool) (hprod : Y 0 * Y 1 * Y 2 = if c then -1 else 1)
    (a b d : Bool) (ht : (a ^^ b ^^ d) ≠ c) :
    halfProj (Y 0) a * (halfProj (Y 1) b * halfProj (Y 2) d) = 0 := by
  have hε : (if c then -1 else 1 : R) = sgn c • (1 : R) := by
    cases c <;> simp [sgn]
  have hY2' : Y 2 = sgn c • (Y 1 * Y 0) := by
    calc Y 2 = Y 1 * (Y 0 * Y 0 * Y 1) * Y 2 := by rw [hY2 0, one_mul, hY2 1, one_mul]
      _ = Y 1 * Y 0 * (Y 0 * Y 1 * Y 2) := by simp only [mul_assoc]
      _ = Y 1 * Y 0 * (sgn c • 1) := by rw [hprod, hε]
      _ = sgn c • (Y 1 * Y 0) := by rw [mul_smul_comm, mul_one]
  have hcomm : Commute (halfProj (Y 1) b) (Y 0) := halfProj_commute (hc 1 0) b
  have key : halfProj (Y 0) a * halfProj (Y 1) b * Y 2 =
      (sgn c * sgn b * sgn a) • (halfProj (Y 0) a * halfProj (Y 1) b) := by
    rw [hY2', mul_smul_comm, ← mul_assoc, mul_assoc (halfProj (Y 0) a), halfProj_mul (hY2 1),
      mul_smul_comm, smul_mul_assoc, mul_assoc, hcomm.eq, ← mul_assoc, halfProj_mul (hY2 0),
      smul_mul_assoc, smul_smul, smul_smul]
  have step := mul_halfProj (halfProj (Y 0) a * halfProj (Y 1) b) (Y 2) d
  rw [← mul_assoc, step, key, smul_smul, sgn_parity a b d c ht, neg_one_smul, add_neg_cancel,
    smul_zero]

end Parity

end B0060

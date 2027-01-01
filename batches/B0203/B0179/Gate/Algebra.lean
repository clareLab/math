module

public import B0179.Gate.Axes
public import Mathlib.Tactic.NoncommRing

@[expose] public noncomputable section

namespace B0179

open B0177

open Matrix

universe u

variable {U : Type u} [Ring U] {ν : Type} [Fintype ν] [DecidableEq ν] (r : SylvesterRank U)

namespace SylvesterRank

open B0177.SylvesterRank

theorem rankOn_neg (A : Matrix ν ν U) : r.rankOn (-A) = r.rankOn A := by
  have h₁ : -A = (-1 : Matrix ν ν U) * A := by rw [Matrix.neg_mul, Matrix.one_mul]
  have h₂ : A = (-1 : Matrix ν ν U) * -A := by rw [Matrix.neg_mul, Matrix.one_mul, neg_neg]
  refine le_antisymm ?_ ?_
  · rw [h₁]
    exact r.rankOn_mul_le_right _ _
  · conv_lhs => rw [h₂]
    exact r.rankOn_mul_le_right _ _

theorem rankOn_sub_comm (A B : Matrix ν ν U) : r.rankOn (A - B) = r.rankOn (B - A) := by
  rw [← neg_sub, rankOn_neg]

theorem rankOn_sub_le_add (A B C : Matrix ν ν U) :
    r.rankOn (A - C) ≤ r.rankOn (A - B) + r.rankOn (B - C) := by
  rw [show A - C = (A - B) + (B - C) by abel]
  exact r.rankOn_add_le _ _

omit [DecidableEq ν] in
theorem rankOn_mul_sub_mul_le (L A B R : Matrix ν ν U) :
    r.rankOn (L * A * R - L * B * R) ≤ r.rankOn (A - B) := by
  rw [show L * A * R - L * B * R = L * (A - B) * R by rw [Matrix.mul_sub, Matrix.sub_mul]]
  exact (r.rankOn_mul_le_left _ _).trans (r.rankOn_mul_le_right _ _)

omit [DecidableEq ν] in
theorem rankOn_sub_le_of_eq {A B L X Y R : Matrix ν ν U} (h : A - B = L * (X - Y) * R) {β : ℝ}
    (hb : r.rankOn (X - Y) ≤ β) : r.rankOn (A - B) ≤ β := by
  rw [h, Matrix.mul_sub, Matrix.sub_mul]
  exact (SylvesterRank.rankOn_mul_sub_mul_le r L X Y R).trans hb

omit [DecidableEq ν] in
theorem rankOn_mul_inner {I J : Matrix ν ν U}
    (hIJI : I * J * I = I) : r.rankOn (J * I) = r.rankOn I := by
  refine le_antisymm (r.rankOn_mul_le_right _ _) ?_
  calc r.rankOn I = r.rankOn (I * (J * I)) := by rw [← Matrix.mul_assoc, hIJI]
    _ ≤ r.rankOn (J * I) := r.rankOn_mul_le_right _ _

theorem rankOn_sub_inner_left {p I J : Matrix ν ν U} (hp : p * p = p) (hIp : I * p = I)
    (hJp : p * J = J) (hIJI : I * J * I = I) :
    r.rankOn (p - J * I) = r.rankOn p - r.rankOn I := by
  have hi : (J * I) * (J * I) = J * I := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc I J I, hIJI]
  have hpi : p * (J * I) = J * I := by rw [← Matrix.mul_assoc, hJp]
  have h := rankOn_complement r hp hi hpi
  rw [Matrix.mul_assoc, hIp, rankOn_mul_inner r hIJI] at h
  exact h

theorem rankOn_sub_inner_right {q I J : Matrix ν ν U} (hq : q * q = q) (hqI : q * I = I)
    (hJq : J * q = J) (hIJI : I * J * I = I) :
    r.rankOn (q - I * J) = r.rankOn q - r.rankOn I := by
  have hi : (I * J) * (I * J) = I * J := by rw [← Matrix.mul_assoc, hIJI]
  have hpi : q * (I * J) = I * J := by rw [← Matrix.mul_assoc, hqI]
  have h := rankOn_complement r hq hi hpi
  have hr : r.rankOn (I * J) = r.rankOn I := by
    refine le_antisymm (r.rankOn_mul_le_left _ _) ?_
    calc r.rankOn I = r.rankOn (I * J * I) := by rw [hIJI]
      _ ≤ r.rankOn (I * J) := r.rankOn_mul_le_left _ _
  rw [Matrix.mul_assoc, hJq, hr] at h
  exact h

end SylvesterRank

section Decoding

variable {ι : Type*} {p₁ I₁ J₁ I₂ J₂ : Matrix ν ν U} {A₀ A₁ A₂ : ι → Matrix ν ν U}
  {β₁ β₂ η : ℝ}

theorem decoded_product (hA₀ : ∀ a, p₁ * A₀ a = A₀ a) (hA₁ : ∀ a, A₁ a * p₁ = A₁ a)
    (h₁ : r.rankOn (p₁ - I₁ * J₁) ≤ β₁) (h₂ : r.rankOn (p₁ - J₂ * I₂) ≤ β₂)
    (hl : ∀ a, r.rankOn (A₂ a - I₂ * A₀ a) ≤ η) (hr : ∀ a, r.rankOn (A₂ a - A₁ a * I₁) ≤ η)
    {a b c : ι} (habc : r.rankOn (A₂ c - A₁ b * A₀ a) ≤ η) :
    r.rankOn (J₁ * A₀ c - J₁ * A₀ b * (J₁ * A₀ a)) ≤ β₁ + 2 * β₂ + 4 * η := by
  have e₁ : r.rankOn (A₀ b - J₂ * A₁ b * I₁) ≤ β₂ + 2 * η := by
    have s₁ : r.rankOn (A₀ b - J₂ * I₂ * A₀ b) ≤ β₂ := by
      refine SylvesterRank.rankOn_sub_le_of_eq r (L := 1) (R := A₀ b) ?_ h₂
      calc A₀ b - J₂ * I₂ * A₀ b = p₁ * A₀ b - J₂ * I₂ * A₀ b := by rw [hA₀ b]
        _ = 1 * (p₁ - J₂ * I₂) * A₀ b := by noncomm_ring
    have s₂ : r.rankOn (J₂ * I₂ * A₀ b - J₂ * A₂ b) ≤ η := by
      rw [SylvesterRank.rankOn_sub_comm r]
      exact SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) (hl b)
    have s₃ : r.rankOn (J₂ * A₂ b - J₂ * A₁ b * I₁) ≤ η :=
      SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) (hr b)
    linarith [SylvesterRank.rankOn_sub_le_add r (A₀ b) (J₂ * I₂ * A₀ b) (J₂ * A₂ b),
      SylvesterRank.rankOn_sub_le_add r (A₀ b) (J₂ * A₂ b) (J₂ * A₁ b * I₁)]
  have t₁ : r.rankOn (J₁ * A₀ b * (J₁ * A₀ a) - J₁ * J₂ * A₁ b * (I₁ * J₁) * A₀ a) ≤
      β₂ + 2 * η :=
    SylvesterRank.rankOn_sub_le_of_eq r (L := J₁) (R := J₁ * A₀ a) (by noncomm_ring) e₁
  have t₂ : r.rankOn (J₁ * J₂ * A₁ b * (I₁ * J₁) * A₀ a - J₁ * J₂ * A₁ b * A₀ a) ≤ β₁ := by
    rw [SylvesterRank.rankOn_sub_comm r]
    refine SylvesterRank.rankOn_sub_le_of_eq r (L := J₁ * J₂ * A₁ b) (R := A₀ a) ?_ h₁
    calc J₁ * J₂ * A₁ b * A₀ a - J₁ * J₂ * A₁ b * (I₁ * J₁) * A₀ a
        = J₁ * J₂ * (A₁ b * p₁) * A₀ a - J₁ * J₂ * A₁ b * (I₁ * J₁) * A₀ a := by rw [hA₁ b]
      _ = J₁ * J₂ * A₁ b * (p₁ - I₁ * J₁) * A₀ a := by noncomm_ring
  have t₃ : r.rankOn (J₁ * J₂ * A₁ b * A₀ a - J₁ * J₂ * A₂ c) ≤ η := by
    rw [SylvesterRank.rankOn_sub_comm r]
    exact SylvesterRank.rankOn_sub_le_of_eq r (L := J₁ * J₂) (R := 1) (by noncomm_ring) habc
  have t₄ : r.rankOn (J₁ * J₂ * A₂ c - J₁ * J₂ * I₂ * A₀ c) ≤ η :=
    SylvesterRank.rankOn_sub_le_of_eq r (L := J₁ * J₂) (R := 1) (by noncomm_ring) (hl c)
  have t₅ : r.rankOn (J₁ * J₂ * I₂ * A₀ c - J₁ * A₀ c) ≤ β₂ := by
    rw [SylvesterRank.rankOn_sub_comm r]
    refine SylvesterRank.rankOn_sub_le_of_eq r (L := J₁) (R := A₀ c) ?_ h₂
    calc J₁ * A₀ c - J₁ * J₂ * I₂ * A₀ c = J₁ * (p₁ * A₀ c) - J₁ * J₂ * I₂ * A₀ c := by
          rw [hA₀ c]
      _ = J₁ * (p₁ - J₂ * I₂) * A₀ c := by noncomm_ring
  rw [SylvesterRank.rankOn_sub_comm r]
  linarith [SylvesterRank.rankOn_sub_le_add r (J₁ * A₀ b * (J₁ * A₀ a))
      (J₁ * J₂ * A₁ b * (I₁ * J₁) * A₀ a) (J₁ * A₀ c),
    SylvesterRank.rankOn_sub_le_add r (J₁ * J₂ * A₁ b * (I₁ * J₁) * A₀ a) (J₁ * J₂ * A₁ b * A₀ a)
      (J₁ * A₀ c),
    SylvesterRank.rankOn_sub_le_add r (J₁ * J₂ * A₁ b * A₀ a) (J₁ * J₂ * A₂ c) (J₁ * A₀ c),
    SylvesterRank.rankOn_sub_le_add r (J₁ * J₂ * A₂ c) (J₁ * J₂ * I₂ * A₀ c) (J₁ * A₀ c)]

theorem decoded_sum (hA₀ : ∀ a, p₁ * A₀ a = A₀ a) (h₂ : r.rankOn (p₁ - J₂ * I₂) ≤ β₂)
    (hl : ∀ a, r.rankOn (A₂ a - I₂ * A₀ a) ≤ η) {a b c : ι}
    (habc : r.rankOn (A₂ c - A₂ b - I₂ * A₀ a) ≤ η) :
    r.rankOn (J₁ * A₀ c - J₁ * A₀ a - J₁ * A₀ b) ≤ 2 * β₂ + 3 * η := by
  have s₁ : r.rankOn (A₀ c - J₂ * I₂ * A₀ c) ≤ β₂ := by
    refine SylvesterRank.rankOn_sub_le_of_eq r (L := 1) (R := A₀ c) ?_ h₂
    calc A₀ c - J₂ * I₂ * A₀ c = p₁ * A₀ c - J₂ * I₂ * A₀ c := by rw [hA₀ c]
      _ = 1 * (p₁ - J₂ * I₂) * A₀ c := by noncomm_ring
  have s₂ : r.rankOn (J₂ * I₂ * A₀ c - J₂ * A₂ c) ≤ η := by
    rw [SylvesterRank.rankOn_sub_comm r]
    exact SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) (hl c)
  have s₃ : r.rankOn (J₂ * A₂ c - (J₂ * A₂ b + J₂ * I₂ * A₀ a)) ≤ η :=
    SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) habc
  have s₄ : r.rankOn (J₂ * A₂ b + J₂ * I₂ * A₀ a - J₂ * I₂ * (A₀ a + A₀ b)) ≤ η :=
    SylvesterRank.rankOn_sub_le_of_eq r (L := J₂) (R := 1) (by noncomm_ring) (hl b)
  have s₅ : r.rankOn (J₂ * I₂ * (A₀ a + A₀ b) - (A₀ a + A₀ b)) ≤ β₂ := by
    rw [SylvesterRank.rankOn_sub_comm r]
    refine SylvesterRank.rankOn_sub_le_of_eq r (L := 1) (R := A₀ a + A₀ b) ?_ h₂
    calc A₀ a + A₀ b - J₂ * I₂ * (A₀ a + A₀ b)
        = p₁ * A₀ a + p₁ * A₀ b - J₂ * I₂ * (A₀ a + A₀ b) := by rw [hA₀ a, hA₀ b]
      _ = 1 * (p₁ - J₂ * I₂) * (A₀ a + A₀ b) := by noncomm_ring
  have hc : r.rankOn (A₀ c - (A₀ a + A₀ b)) ≤ 2 * β₂ + 3 * η := by
    linarith [SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * I₂ * A₀ c) (J₂ * A₂ c),
      SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * A₂ c) (J₂ * A₂ b + J₂ * I₂ * A₀ a),
      SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * A₂ b + J₂ * I₂ * A₀ a)
        (J₂ * I₂ * (A₀ a + A₀ b)),
      SylvesterRank.rankOn_sub_le_add r (A₀ c) (J₂ * I₂ * (A₀ a + A₀ b)) (A₀ a + A₀ b)]
  exact SylvesterRank.rankOn_sub_le_of_eq r (L := J₁) (R := 1) (by noncomm_ring) hc

theorem decoded_rank (a : ι) (hA₀ : p₁ * A₀ a = A₀ a) (h₁ : r.rankOn (p₁ - I₁ * J₁) ≤ β₁) :
    r.rankOn (A₀ a) - β₁ ≤ r.rankOn (J₁ * A₀ a) ∧ r.rankOn (J₁ * A₀ a) ≤ r.rankOn (A₀ a) := by
  refine ⟨?_, r.rankOn_mul_le_right _ _⟩
  have e : A₀ a = I₁ * (J₁ * A₀ a) + (p₁ - I₁ * J₁) * A₀ a := by
    rw [Matrix.sub_mul, hA₀]
    noncomm_ring
  have h := r.rankOn_add_le (I₁ * (J₁ * A₀ a)) ((p₁ - I₁ * J₁) * A₀ a)
  rw [← e] at h
  linarith [r.rankOn_mul_le_right I₁ (J₁ * A₀ a), r.rankOn_mul_le_left (p₁ - I₁ * J₁) (A₀ a)]

end Decoding

end B0179

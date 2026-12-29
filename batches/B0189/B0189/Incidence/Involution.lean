module

public import B0189.Incidence.Expression
public import B0189.Incidence.Complement
public import B0189.Incidence.Isomorphism
public import B0189.MagicSquare.Conditional

@[expose] public section

namespace B0189.Incidence

variable {R : Type} [Ring R] {K A B P Q S T : R}

theorem IsCoordinate.inverse_eq (ha : IsCoordinate K A) (hb : IsCoordinate K B)
    (h : A * B = K) (hs : A * A = K) : B = A := by
  calc
    B = A * A * B := by rw [hs, hb.left]
    _ = A := by rw [mul_assoc, h, ha.right]

theorem IsCoordinate.inverse_quadratic (ha : IsCoordinate K A) (hb : IsCoordinate K B)
    (h : A * B = K) (hs : A * A + K = 6 * A) : B = 6 * K - A := by
  have he := congrArg (fun x => x * B) hs
  rw [add_mul, mul_assoc A, h, ha.right, hb.left, mul_assoc, h, add_comm] at he
  exact eq_sub_iff_add_eq.mpr he

variable [Algebra ℂ R]

theorem isCoordinate_half (ha : IsCoordinate K A) (he : P + P = A) :
    IsCoordinate K P := by
  constructor
  · apply eq_of_add_self_eq
    rw [← mul_add, he, ha.left]
  · apply eq_of_add_self_eq
    rw [← add_mul, he, ha.right]

theorem idempotent_of_sign (hk : K * K = K) (hs : IsCoordinate K S)
    (he : P + P = K - S) (hh : S * S = K) : IsCoordinate K P ∧ P * P = P := by
  have hp := isCoordinate_half ((IsCoordinate.mk hk hk).sub hs) he
  have h : (P + P) * (P + P) = (P + P) + (P + P) := by
    rw [he, sub_mul, mul_sub, mul_sub, hk, hs.left, hs.right, hh]
    abel
  rw [add_mul, mul_add] at h
  exact ⟨hp, eq_of_add_self_eq (eq_of_add_self_eq h)⟩

theorem disjoint_of_sign (hp : P + P = K - S) (hq : Q + Q = K - T)
    (hz : (K - S) * (K - T) = 0) : P * Q = 0 := by
  rw [← hp, ← hq, add_mul, mul_add] at hz
  apply eq_of_add_self_eq
  apply eq_of_add_self_eq
  rw [hz, add_zero, add_zero]

theorem split_of_sign {L U : R} (hp : P + P = K - S) (hq : Q + Q = K - T)
    (hl : L + L = K - U) (hs : (K - S) + (K - T) = K - U) : P + Q = L := by
  apply eq_of_add_self_eq
  rw [add_add_add_comm, hp, hq, hl, hs]

theorem exists_idempotent (hk : K * K = K) (hs : IsCoordinate K S) (hh : S * S = K) :
    ∃ P, IsCoordinate K P ∧ P * P = P ∧ S = K - 2 * P := by
  let P := (2 : ℂ)⁻¹ • (K - S)
  have he : P + P = K - S := by
    rw [← two_smul ℂ, show P = _ from rfl, smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  have hp := idempotent_of_sign hk hs he hh
  exact ⟨P, hp.1, hp.2, by rw [two_mul, he, sub_sub_cancel]⟩

end B0189.Incidence

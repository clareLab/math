module

public import B0191.Hyperlinear.LeastProjection

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder
open Matrix

variable {d : ℕ} {A B : ComplexMatrix d}

def resolvent (A : ComplexMatrix d) : ComplexMatrix d := (1 + A)⁻¹

theorem resolvent_posDef (ha : A.PosSemidef) : (resolvent A).PosDef :=
  (Matrix.PosDef.one.add_posSemidef ha).inv

theorem resolvent_mul (ha : A.PosSemidef) : resolvent A * (1 + A) = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.PosDef.one.add_posSemidef ha).isUnit)

theorem mul_resolvent (ha : A.PosSemidef) : (1 + A) * resolvent A = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.PosDef.one.add_posSemidef ha).isUnit)

theorem resolvent_sub (ha : A.PosSemidef) (hb : B.PosSemidef) :
    let R := resolvent A
    let D := resolvent (A + B)
    R - D = star (R - D) * (R - D) + star (R - D) * A * (R - D) + star D * B * D := by
  let R := resolvent A
  let D := resolvent (A + B)
  have he : star R = R := (resolvent_posDef ha).isHermitian
  have hf : star D = D := (resolvent_posDef (ha.add hb)).isHermitian
  have h₁ : R * A = 1 - R := by
    have hh := resolvent_mul ha
    rw [mul_add, mul_one] at hh
    exact eq_sub_of_add_eq' hh
  have h₂ : A * R = 1 - R := by
    have hh := mul_resolvent ha
    rw [add_mul, one_mul] at hh
    exact eq_sub_of_add_eq' hh
  have h₃ : D * B = 1 - D - D * A := by
    have hh := resolvent_mul (ha.add hb)
    rw [mul_add, mul_one, mul_add] at hh
    exact eq_sub_of_add_eq' (eq_sub_of_add_eq' hh)
  dsimp only
  rw [star_sub, he, hf, sub_mul _ _ A, h₁, h₃, sub_mul, sub_mul, sub_mul,
    mul_sub, mul_sub, mul_sub, mul_sub]
  change A * resolvent A = 1 - resolvent A at h₂
  simp only [one_mul, mul_assoc, h₂, mul_sub, sub_mul, mul_one]
  abel

theorem resolvent_antitone (ha : A.PosSemidef) (hb : B.PosSemidef) :
    (resolvent A - resolvent (A + B)).PosSemidef := by
  rw [resolvent_sub ha hb]
  exact ((Matrix.posSemidef_conjTranspose_mul_self _).add
    (ha.conjTranspose_mul_mul_same _)).add (hb.conjTranspose_mul_mul_same _)

theorem one_sub_resolvent (ha : A.PosSemidef) : (1 - resolvent A).PosSemidef := by
  simpa [resolvent] using resolvent_antitone Matrix.PosSemidef.zero ha

theorem resolvent_contraction (ha : A.PosSemidef) :
    Spectral.IsContraction (resolvent A) := by
  let R := resolvent A
  have he : Rᴴ = R := (resolvent_posDef ha).isHermitian
  have hm : Rᴴ * A * R = R - Rᴴ * R := by
    have hh := resolvent_mul ha
    rw [mul_add, mul_one] at hh
    rw [he, show R * A = 1 - R from eq_sub_of_add_eq' hh, sub_mul, one_mul]
  have hs : (1 - Rᴴ * R).PosSemidef := by
    rw [← sub_add_sub_cancel _ R, ← hm]
    exact (one_sub_resolvent ha).add (ha.conjTranspose_mul_mul_same R)
  intro x
  have hx := (Complex.nonneg_iff.mp (hs.dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec, one_mulVec, dotProduct_sub, Complex.sub_re] at hx
  change Spectral.euclideanSq (R *ᵥ x) ≤ Spectral.euclideanSq x
  rw [Spectral.euclideanSq_mulVec, Spectral.euclideanSq_eq]
  exact sub_nonneg.mp hx

end

end B0191

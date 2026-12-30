module

public import B0191.Hyperlinear.ProjectionGap
public import B0191.Hyperlinear.CornerGap

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Matrix

variable {G : Type} {d : ℕ} {P q : ComplexMatrix d}

theorem commutator_compression_bound (hP : star P = P) (hq : star q = q) (hq' : q * q = q)
    (hpq : P * q = q) (u : ComplexMatrix d) :
    ‖matrixVector (u * q - q * u)‖ ^ 2 ≤
      2 * ‖matrixVector (P * u * P * q - q * (P * u * P))‖ ^ 2 +
      8 * ‖matrixVector (u * P - P * u)‖ ^ 2 := by
  let X := u * P - P * u
  let Y := P * u * P * q - q * (P * u * P)
  have hqp : q * P = q := Spectral.mul_eq_self_of_mul_eq_self hP hq hpq
  have he : u * q - q * u = Y + (X * q + q * X) := by
    unfold Y X
    rw [mul_assoc (P * u) P, hpq, ← mul_assoc q, ← mul_assoc q, hqp, sub_mul, mul_sub,
      mul_assoc u P, hpq, ← mul_assoc q P, hqp, mul_assoc q u]
    abel
  rw [he]
  have hc := projection_contraction hq hq'
  linarith only [matrixVector_add_sq_le Y (X * q + q * X),
    matrixVector_add_sq_le (X * q) (q * X), matrixVector_contraction hc X,
    matrixVector_contraction_right hq hc X]

def cornerEnergy (S : Finset G) (U : G → UnitaryMatrix d) (P q : ComplexMatrix d) : ℝ :=
  Spectral.commutatorEnergy (fun g : S => P * (U g).val * P) q

theorem commutatorEnergy_corner_bound (S : Finset G) (U : G → UnitaryMatrix d)
    (hP : star P = P) (hq : star q = q) (hq' : q * q = q) (hpq : P * q = q) :
    commutatorEnergy S U q ≤ 2 * cornerEnergy S U P q + 8 * commutatorEnergy S U P := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun g : S => fun _ =>
    commutator_compression_bound hP hq hq' hpq (U g).val
  simp only [matrixVector_sq_eq, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← mul_div_assoc, ← add_div] at h
  rw [commutatorEnergy_eq, commutatorEnergy_eq, cornerEnergy]
  unfold Spectral.commutatorEnergy
  simp only [Fintype.card_fin, ← mul_div_assoc, ← add_div]
  rw [mul_comm (4 * _ : ℝ)]
  have he := div_le_div_of_nonneg_right h (by positivity : 0 ≤ (4 : ℝ) * Fintype.card S)
  simpa only [div_div] using he

theorem projection_complement_energy (S : Finset G) (U : G → UnitaryMatrix d)
    (hP : star P = P) (hP' : P * P = P) (hq : star q = q) (hq' : q * q = q)
    (hpq : P * q = q) :
    commutatorEnergy S U q ≤
      2 * commutatorEnergy S U P + 2 * (normalizedTrace P - normalizedTrace q) := by
  have hqp : q * P = q := Spectral.mul_eq_self_of_mul_eq_self hP hq hpq
  have ht := energy_sub_le S U P q
  rw [matrixVector_sub, norm_sub_rev, ← matrixVector_sub, ← normalizedTrace_star_mul,
    star_sub, hP, hq, sub_mul, mul_sub, mul_sub, hP', hpq, hqp, hq', sub_self, sub_zero,
    normalizedTrace_sub] at ht
  exact ht

end

end B0191

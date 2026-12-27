module

public import B0142.Detection.Roots
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace B0142

open Real Set

theorem solution_of_linear_system {A B P Q : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : A * P + B * Q⁻¹ = 2)
    (h2 : A * P⁻¹ + B * Q = 2) :
    A * (P * Q - (P * Q)⁻¹) = 2 * (Q - Q⁻¹) ∧ B * (P * Q - (P * Q)⁻¹) = 2 * (P - P⁻¹) := by
  constructor
  · calc A * (P * Q - (P * Q)⁻¹) = Q * (A * P + B * Q⁻¹) - Q⁻¹ * (A * P⁻¹ + B * Q) := by
          field_simp
          ring
      _ = 2 * (Q - Q⁻¹) := by rw [h1, h2]; ring
  · calc B * (P * Q - (P * Q)⁻¹) = P * (A * P⁻¹ + B * Q) - P⁻¹ * (A * P + B * Q⁻¹) := by
          field_simp
          ring
      _ = 2 * (P - P⁻¹) := by rw [h1, h2]; ring

theorem critical_point_equations {u v s : ℝ} (hsum : 0 < (u + v) * s)
    (h1 : exp (u * s - u ^ 2 / 2) + exp (-(v * s) - v ^ 2 / 2) = 2)
    (h2 : exp (-(u * s) - u ^ 2 / 2) + exp (v * s - v ^ 2 / 2) = 2) :
    exp (-(u ^ 2 / 2)) = 2 * sinh (v * s) / sinh ((u + v) * s) ∧
      exp (-(v ^ 2 / 2)) = 2 * sinh (u * s) / sinh ((u + v) * s) := by
  have hP : exp (u * s) ≠ 0 := (exp_pos _).ne'
  have hQ : exp (v * s) ≠ 0 := (exp_pos _).ne'
  have e1 : exp (u * s - u ^ 2 / 2) = exp (-(u ^ 2 / 2)) * exp (u * s) := by
    rw [← exp_add]
    ring_nf
  have e2 : exp (-(v * s) - v ^ 2 / 2) = exp (-(v ^ 2 / 2)) * (exp (v * s))⁻¹ := by
    rw [← exp_neg, ← exp_add]
    ring_nf
  have e3 : exp (-(u * s) - u ^ 2 / 2) = exp (-(u ^ 2 / 2)) * (exp (u * s))⁻¹ := by
    rw [← exp_neg, ← exp_add]
    ring_nf
  have e4 : exp (v * s - v ^ 2 / 2) = exp (-(v ^ 2 / 2)) * exp (v * s) := by
    rw [← exp_add]
    ring_nf
  rw [e1, e2] at h1
  rw [e3, e4] at h2
  obtain ⟨k1, k2⟩ := solution_of_linear_system hP hQ h1 h2
  have hsh : sinh ((u + v) * s) =
      (exp (u * s) * exp (v * s) - (exp (u * s) * exp (v * s))⁻¹) / 2 := by
    rw [sinh_eq, exp_neg, ← exp_add]
    ring_nf
  have hpos : 0 < sinh ((u + v) * s) := sinh_pos_iff.2 hsum
  have hu : sinh (u * s) = (exp (u * s) - (exp (u * s))⁻¹) / 2 := by rw [sinh_eq, exp_neg]
  have hv : sinh (v * s) = (exp (v * s) - (exp (v * s))⁻¹) / 2 := by rw [sinh_eq, exp_neg]
  constructor
  · rw [eq_div_iff hpos.ne', hsh, hv]
    linear_combination k1 / 2
  · rw [eq_div_iff hpos.ne', hsh, hu]
    linear_combination k2 / 2

theorem critical_point_mixture {a h s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (h1 : mixtureDensity a h s = 1) (h2 : mixtureDensity a h (-s) = 1) :
    exp (-((a + h) ^ 2 / 2)) = 2 * sinh ((a - h) * s) / sinh (2 * a * s) ∧
      exp (-((a - h) ^ 2 / 2)) = 2 * sinh ((a + h) * s) / sinh (2 * a * s) := by
  have k := critical_point_equations (u := a + h) (v := a - h) (s := s)
    (by nlinarith) (by
      unfold mixtureDensity at h1
      rw [show (a + h) * s - (a + h) ^ 2 / 2 = (h + a) * s - (h + a) ^ 2 / 2 by ring,
        show -((a - h) * s) - (a - h) ^ 2 / 2 = (h - a) * s - (h - a) ^ 2 / 2 by ring]
      linarith) (by
      unfold mixtureDensity at h2
      rw [show -((a + h) * s) - (a + h) ^ 2 / 2 = (h + a) * -s - (h + a) ^ 2 / 2 by ring,
        show (a - h) * s - (a - h) ^ 2 / 2 = (h - a) * -s - (h - a) ^ 2 / 2 by ring]
      linarith)
  rw [show (a + h + (a - h)) * s = 2 * a * s by ring] at k
  exact k

end B0142

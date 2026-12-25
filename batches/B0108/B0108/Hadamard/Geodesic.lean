module

public import B0039.Hadamard.Barycenter

@[expose] public section

namespace B0108

open B0039

noncomputable section

theorem weighted_sq_ge {l p q D : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (hD : 0 ≤ D) (hpq : D ≤ p + q) :
    l * (1 - l) * D ^ 2 ≤ (1 - l) * p ^ 2 + l * q ^ 2 := by
  have e : (1 - l) * p ^ 2 + l * q ^ 2 - l * (1 - l) * (p + q) ^ 2 =
      ((1 - l) * p - l * q) ^ 2 := by ring
  have h2 : D ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ hD hpq 2
  have h3 : 0 ≤ l * (1 - l) := mul_nonneg h0 (by linarith)
  nlinarith [sq_nonneg ((1 - l) * p - l * q), mul_le_mul_of_nonneg_left h2 h3]

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [IsHadamard X]

theorem exists_geodesicPoint (x y : X) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    ∃ z : X, ∀ w : X, dist w z ^ 2 ≤
      (1 - l) * dist w x ^ 2 + l * dist w y ^ 2 - l * (1 - l) * dist x y ^ 2 := by
  have : Nonempty X := ⟨x⟩
  let w : Bool → ℝ := fun b => if b then l else 1 - l
  let pts : Bool → X := fun b => if b then y else x
  have hw : ∀ b, 0 ≤ w b := fun b => by
    cases b
    · show 0 ≤ 1 - l
      linarith
    · exact h0
  have hsum : ∑ b, w b = 1 := by
    rw [Fintype.sum_bool]
    show l + (1 - l) = 1
    ring
  have hF : ∀ z, wvar w pts z = (1 - l) * dist z x ^ 2 + l * dist z y ^ 2 := fun z => by
    rw [wvar, Fintype.sum_bool]
    show l * dist z y ^ 2 + (1 - l) * dist z x ^ 2 = _
    ring
  obtain ⟨b, hb⟩ := exists_min_wvar hw hsum pts
  refine ⟨b, fun v => ?_⟩
  have hv := variance_ineq hw hsum pts hb v
  rw [hF, hF] at hv
  have hlow := weighted_sq_ge h0 h1 dist_nonneg (dist_triangle_left x y b)
  linarith

omit [CompleteSpace X] [IsHadamard X] in
theorem dist_of_geodesicPoint {x y z : X} {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1)
    (hz : ∀ w : X, dist w z ^ 2 ≤
      (1 - l) * dist w x ^ 2 + l * dist w y ^ 2 - l * (1 - l) * dist x y ^ 2) :
    dist x z = l * dist x y ∧ dist z y = (1 - l) * dist x y := by
  have hx := hz x
  have hy := hz y
  rw [dist_self] at hx
  rw [dist_self, dist_comm y x] at hy
  have hD := dist_nonneg (x := x) (y := y)
  have ax : dist x z ≤ l * dist x y := by
    have h : dist x z ^ 2 ≤ (l * dist x y) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg h0 hD) two_ne_zero).1 h
  have ay : dist y z ≤ (1 - l) * dist x y := by
    have h : dist y z ^ 2 ≤ ((1 - l) * dist x y) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (by linarith) hD) two_ne_zero).1 h
  have tri := dist_triangle x z y
  rw [dist_comm z y] at tri ⊢
  constructor <;> linarith

end

end B0108

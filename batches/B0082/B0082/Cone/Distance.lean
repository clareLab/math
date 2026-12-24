module

public import B0082.Cone.Plane
public import B0082.Cone.Basic

@[expose] public section

namespace B0082

open Real
open scoped NNReal

theorem sqrt_cone_triangle {r₁ r₂ r₃ α β γ : ℝ} (h1 : 0 ≤ r₁) (h2 : 0 ≤ r₂) (h3 : 0 ≤ r₃)
    (hαπ : α ≤ π) (hβπ : β ≤ π) (hγ : 0 ≤ γ) (hγαβ : γ ≤ α + β) :
    √(r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos γ) ≤
      √(r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos α) +
        √(r₂ ^ 2 + r₃ ^ 2 - 2 * r₂ * r₃ * Real.cos β) := by
  have h13 : 0 ≤ 2 * r₁ * r₃ := by positivity
  have h12 : 0 ≤ 2 * r₁ * r₂ := by positivity
  rcases le_or_gt (α + β) π with hab | hab
  · calc √(r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos γ)
        ≤ ‖polar r₁ 0 - polar r₃ (α + β)‖ := by
          rw [norm_polar_sub_polar, zero_sub, Real.cos_neg]
          refine Real.sqrt_le_sqrt ?_
          have := Real.cos_le_cos_of_nonneg_of_le_pi hγ hab hγαβ
          nlinarith
      _ ≤ ‖polar r₁ 0 - polar r₂ α‖ + ‖polar r₂ α - polar r₃ (α + β)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = _ := by
          rw [norm_polar_sub_polar, norm_polar_sub_polar, zero_sub, Real.cos_neg,
            show α - (α + β) = -β by ring, Real.cos_neg]
  · calc √(r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos γ)
        ≤ ‖polar r₁ 0 - polar r₃ π‖ := by
          rw [norm_polar_sub_polar, zero_sub, Real.cos_neg, Real.cos_pi]
          refine Real.sqrt_le_sqrt ?_
          have := Real.neg_one_le_cos γ
          nlinarith
      _ ≤ ‖polar r₁ 0 - polar r₂ (π - β)‖ + ‖polar r₂ (π - β) - polar r₃ π‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by
          rw [norm_polar_sub_polar, norm_polar_sub_polar, zero_sub, Real.cos_neg,
            show π - β - π = -β by ring, Real.cos_neg]
          refine add_le_add_left (Real.sqrt_le_sqrt ?_) _
          have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
            (show π - β ≤ α by linarith)
          nlinarith

theorem min_pi_le_add {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : c ≤ a + b) :
    min π c ≤ min π a + min π b := by
  have hπ := Real.pi_pos
  rcases le_total π a with h1 | h1 <;> rcases le_total π b with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]
    linarith [min_le_left π c]
  · rw [min_eq_left h1, min_eq_right h2]
    linarith [min_le_left π c]
  · rw [min_eq_right h1, min_eq_left h2]
    linarith [min_le_left π c]
  · rw [min_eq_right h1, min_eq_right h2]
    exact (min_le_right π c).trans h

variable {Y : Type*} (δ : Y → Y → ℝ)

theorem euclideanConeDist_eq_norm (x y : ℝ≥0 × Y) :
    euclideanConeDist δ x y = ‖polar x.1 0 - polar y.1 (min π (δ x.2 y.2))‖ := by
  rw [norm_polar_sub_polar, zero_sub, Real.cos_neg]
  rfl

theorem euclideanConeDist_self (hδ : ∀ p, δ p p = 0) (x : ℝ≥0 × Y) :
    euclideanConeDist δ x x = 0 := by
  unfold euclideanConeDist
  rw [hδ, min_eq_right Real.pi_pos.le, Real.cos_zero]
  rw [show (x.1 : ℝ) ^ 2 + x.1 ^ 2 - 2 * x.1 * x.1 * 1 = 0 by ring, Real.sqrt_zero]

theorem euclideanConeDist_comm (hδ : ∀ p q, δ p q = δ q p) (x y : ℝ≥0 × Y) :
    euclideanConeDist δ x y = euclideanConeDist δ y x := by
  unfold euclideanConeDist
  rw [hδ]
  congr 1
  ring

theorem euclideanConeDist_triangle (hδ0 : ∀ p, δ p p = 0) (hδ : ∀ p q, δ p q = δ q p)
    (hδt : ∀ p q r, δ p r ≤ δ p q + δ q r) (x y z : ℝ≥0 × Y) :
    euclideanConeDist δ x z ≤ euclideanConeDist δ x y + euclideanConeDist δ y z := by
  have hnn : ∀ p q, 0 ≤ δ p q := fun p q => by
    have := hδt p q p
    rw [hδ0, hδ q p] at this
    linarith
  have hπ := Real.pi_pos
  exact sqrt_cone_triangle x.1.2 y.1.2 z.1.2 (min_le_left _ _) (min_le_left _ _)
    (le_min hπ.le (hnn _ _)) (min_pi_le_add (hnn _ _) (hnn _ _) (hδt _ _ _))

end B0082

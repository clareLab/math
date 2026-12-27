module

public import SelbergOrthogonality.Artin.MovingBounds
public import SelbergOrthogonality.Artin.MovingCont

@[expose] public section

noncomputable section

open Complex Filter Set

namespace Selberg.Reflection.Data

theorem solY_fields {ι : Type*} [DecidableEq ι] (A : Data ι) (hS : A.Small) {ε : ℝ}
    (hε : 0 ≤ ε) (hεκ : ε ≤ A.κ) (i : ι) {a m K κ : ℝ}
    (hℓ : ∀ t, A.Γ.ℓ i t ≤ a + Real.log (2 + |t|))
    (hup : ∀ t, (deriv (A.Γ.G i) (1 / 2 + pt 0 t) / A.Γ.G i (1 / 2 + pt 0 t)).re ≤
      m / 2 * Real.log (2 + |t|) + K)
    (hlow : ∀ t, m / 2 * Real.log (2 + |t|) - K ≤
      (deriv (A.Γ.G i) (1 / 2 + pt 0 t) / A.Γ.G i (1 / 2 + pt 0 t)).re)
    (hκ : A.P.r < κ) (hm : A.P.r ≤ m / 2) :
    ∃ C : ℝ, 0 < C ∧ (∀ y t, deriv ((A.solY hS hε hεκ y).phase i) t ≤ C * Real.log (2 + |t|)) ∧
      (∀ y, |(A.solY hS hε hεκ y).phase i 0| ≤ C) ∧
      ∀ᶠ T : ℕ in Filter.atTop, ∀ y, ∀ t ∈ Set.Icc ((T : ℝ) / 4) (4 * T),
        (m / 2 - κ) * Real.log T ≤ deriv ((A.solY hS hε hεκ y).phase i) t ∧
          deriv ((A.solY hS hε hεκ y).phase i) t ≤ (m / 2 + κ) * Real.log T := by
  set c1 := m / 2 + A.P.r + max (K + A.P.r * a) 0 / Real.log 2
  set c2 := Real.pi + A.P.r * (a + Real.log 2)
  refine ⟨max (max c1 c2) 1, by positivity, fun y t => ?_, fun y => ?_, ?_⟩
  · have h := (A.solY hS hε hεκ y).phase_deriv_le_log i hℓ hup t
    have hl : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    exact h.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hl)
  · have h := (A.solY hS hε hεκ y).phase_zero_le i
    have h0 := hℓ 0
    simp only [abs_zero, add_zero] at h0
    have h2 : A.P.r * A.Γ.ℓ i 0 ≤ A.P.r * (a + Real.log 2) :=
      mul_le_mul_of_nonneg_left h0 A.P.r_pos.le
    exact h.trans ((by linarith : Real.pi + A.P.r * A.Γ.ℓ i 0 ≤ c2).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
  · filter_upwards [Sol.phase_spacing i hℓ hup hlow hκ hm] with T hT y t ht
    exact hT _ t ht

end Selberg.Reflection.Data

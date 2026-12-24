module

public import SelbergOrthogonality.ShortPrimes.ZetaDisc

@[expose] public section

noncomputable section
open Complex Set Metric

namespace Selberg.Reflection

theorem riemannZeta_ne_zero_of_half_lt_re (hRH : RiemannHypothesis) {s : ℂ}
    (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro h
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, he⟩
    have hh := congrArg Complex.re he
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have := hRH s h htriv hs1
  linarith

theorem exists_norm_deriv_riemannZeta_div_le_log (hRH : RiemannHypothesis) {σ : ℝ}
    (hσ : 1 / 2 < σ) : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, σ ≤ s.re → s.re ≤ 2 → 3 ≤ |s.im| →
      ‖deriv riemannZeta s / riemannZeta s‖ ≤ C * Real.log |s.im| := by
  obtain ⟨C, hC, hb⟩ := Selberg.ShortPrimes.zeta_disc_bound hRH
  let δ := min (σ - 1 / 2) 1
  have hd : 0 < δ := lt_min (by linarith) zero_lt_one
  have hd1 : δ ≤ 1 := min_le_right _ _
  refine ⟨C / δ, div_pos hC hd, fun s hslo hshi ht => ?_⟩
  have hsep : ∀ ρ : ℂ, ρ.re = 1 / 2 → riemannZeta ρ = 0 → δ ≤ ‖s - ρ‖ := by
    intro ρ hρ _
    refine (min_le_left _ _).trans ?_
    have h := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hρ, abs_of_nonneg (by linarith : 0 ≤ s.re - 1 / 2)] at h
    linarith
  calc
    _ ≤ C * Real.log |s.im| / δ := hb s δ (by linarith) hshi ht hd hd1 hsep
    _ = _ := by ring

end Selberg.Reflection

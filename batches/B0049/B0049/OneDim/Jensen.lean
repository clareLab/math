module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace B0049

open MeasureTheory Set

theorem ConvexOn.exists_supporting_line {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Ioi 0) ψ) {c : ℝ}
    (hc : 0 < c) : ∃ s, ∀ t, 0 < t → ψ c + s * (t - c) ≤ ψ t := by
  set S := (fun u ↦ (ψ c - ψ u) / (c - u)) '' Ioo 0 c
  have hSne : S.Nonempty := ⟨_, c / 2, ⟨by positivity, by linarith⟩, rfl⟩
  have hright : ∀ u ∈ Ioo 0 c, ∀ t, c < t → (ψ c - ψ u) / (c - u) ≤ (ψ t - ψ c) / (t - c) :=
    fun u hu t ht ↦ hψ.slope_mono_adjacent hu.1 (show (0 : ℝ) < t by linarith) hu.2 ht
  have hbdd : BddAbove S := ⟨(ψ (c + 1) - ψ c) / (c + 1 - c), by
    rintro _ ⟨u, hu, rfl⟩
    exact hright u hu (c + 1) (by linarith)⟩
  refine ⟨sSup S, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t c with h | h | h
  · have h1 : (ψ c - ψ t) / (c - t) ≤ sSup S := le_csSup hbdd ⟨t, ⟨ht, h⟩, rfl⟩
    rw [div_le_iff₀ (by linarith)] at h1
    nlinarith
  · subst h
    simp
  · have h1 : sSup S ≤ (ψ t - ψ c) / (t - c) := csSup_le hSne (by
      rintro _ ⟨u, hu, rfl⟩
      exact hright u hu t h)
    rw [le_div_iff₀ (by linarith)] at h1
    nlinarith

theorem sizeBiased_jensen {α : Type*} [MeasurableSpace α] {ν : Measure α} {T : α → ℝ}
    {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ (Ioi 0) ψ) {c : ℝ} (hc : 0 < c) (hT : ∀ᵐ x ∂ν, 0 < T x)
    (hT1 : Integrable T ν) (hT2 : Integrable (fun x ↦ T x ^ 2) ν)
    (hTψ : Integrable (fun x ↦ T x * ψ (T x)) ν)
    (hmom : ∫ x, T x ^ 2 ∂ν = c * ∫ x, T x ∂ν) :
    ψ c * ∫ x, T x ∂ν ≤ ∫ x, T x * ψ (T x) ∂ν := by
  obtain ⟨s, hs⟩ := ConvexOn.exists_supporting_line hψ hc
  have hpt : ∀ᵐ x ∂ν, ψ c * T x + s * (T x ^ 2 - c * T x) ≤ T x * ψ (T x) := by
    filter_upwards [hT] with x hx
    have := hs (T x) hx
    nlinarith
  have h1 : Integrable (fun x ↦ ψ c * T x) ν := hT1.const_mul _
  have h2 : Integrable (fun x ↦ s * (T x ^ 2 - c * T x)) ν :=
    (hT2.sub (hT1.const_mul c)).const_mul s
  have h3 : Integrable (fun x ↦ c * T x) ν := hT1.const_mul c
  have hint : Integrable (fun x ↦ ψ c * T x + s * (T x ^ 2 - c * T x)) ν := h1.add h2
  have h := integral_mono_ae hint hTψ hpt
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, integral_sub hT2 h3,
    integral_const_mul, hmom, sub_self, mul_zero, add_zero] at h
  exact h

end B0049

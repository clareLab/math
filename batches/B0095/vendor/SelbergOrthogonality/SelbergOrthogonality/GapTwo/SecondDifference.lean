module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section
open Real Filter Set Topology

namespace Selberg.GapTwo

theorem no_power_seq {d c a₀ b₀ : ℝ} (hd1 : 1 < d) (hd2 : d < 2) (hc : 0 < c) (hb : 0 < b₀)
    (h : ∀ᶠ m : ℕ in atTop, ∃ n : ℕ, (n : ℝ) = c * (a₀ + b₀ * m) ^ d) : False := by
  set φ : ℝ → ℝ := fun t => c * (a₀ + b₀ * t) ^ d with hφ
  set φ₁ : ℝ → ℝ := fun t => c * (d * (a₀ + b₀ * t) ^ (d - 1) * b₀) with hφ₁
  set K := c * d * (d - 1) * b₀ ^ 2 with hK
  have hK0 : 0 < K := by
    have : 0 < d - 1 := by linarith
    positivity
  have hlin : ∀ t, HasDerivAt (fun t : ℝ => a₀ + b₀ * t) b₀ t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul b₀).const_add a₀
  have hd1' : ∀ t, 0 < a₀ + b₀ * t → HasDerivAt φ (φ₁ t) t := by
    intro t ht
    have := ((hasDerivAt_rpow_const (p := d) (Or.inl ht.ne')).comp t (hlin t)).const_mul c
    simpa [hφ, hφ₁, Function.comp] using this
  have hd2' : ∀ t, 0 < a₀ + b₀ * t →
      HasDerivAt φ₁ (K * (a₀ + b₀ * t) ^ (d - 2)) t := by
    intro t ht
    have := (((hasDerivAt_rpow_const (p := d - 1) (Or.inl ht.ne')).comp t (hlin t)).const_mul
      (c * d)).mul_const b₀
    convert this using 1
    · funext t
      simp only [hφ₁, Function.comp]
      ring
    · rw [hK, show d - 1 - 1 = d - 2 by ring]
      ring
  have hpos : ∀ᶠ m : ℕ in atTop, 0 < a₀ + b₀ * m := by
    have : Tendsto (fun m : ℕ => a₀ + b₀ * (m : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
    exact this.eventually (eventually_gt_atTop 0)
  have hsmall : ∀ᶠ m : ℕ in atTop, 2 * K * (a₀ + b₀ * m) ^ (d - 2) < 1 := by
    have h1 : Tendsto (fun m : ℕ => a₀ + b₀ * (m : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
    have h2 : Tendsto (fun m : ℕ => (a₀ + b₀ * (m : ℝ)) ^ (d - 2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop (y := 2 - d) (by linarith)).comp h1
      rw [neg_sub] at this
      exact this
    have := (h2.const_mul (2 * K)).eventually (gt_mem_nhds (by norm_num : (2 * K) * 0 < 1))
    simpa [mul_assoc] using this
  have hall := (((h.and ((tendsto_add_atTop_nat 1).eventually h)).and
    ((tendsto_add_atTop_nat 2).eventually h)).and hpos).and hsmall
  obtain ⟨m, ⟨⟨⟨⟨hm0, hm1⟩, hm2⟩, hmp⟩, hms⟩⟩ := hall.exists
  obtain ⟨n₀, hn₀⟩ := hm0
  obtain ⟨n₁, hn₁⟩ := hm1
  obtain ⟨n₂, hn₂⟩ := hm2
  push_cast at hn₁ hn₂
  have hreg : ∀ t, (m : ℝ) ≤ t → 0 < a₀ + b₀ * t := fun t ht => by nlinarith
  have hcont : ∀ x y : ℝ, (m : ℝ) ≤ x → ContinuousOn φ (Icc x y) := fun x y hx t ht =>
    (hd1' t (hreg t (le_trans hx ht.1))).continuousAt.continuousWithinAt
  obtain ⟨ζ₁, hζ₁, hs₁⟩ := exists_hasDerivAt_eq_slope φ φ₁ (by linarith : (m : ℝ) < m + 1)
    (hcont _ _ le_rfl) fun t ht => hd1' t (hreg t ht.1.le)
  obtain ⟨ζ₂, hζ₂, hs₂⟩ := exists_hasDerivAt_eq_slope φ φ₁ (by linarith : (m : ℝ) + 1 < m + 2)
    (hcont _ _ (by linarith)) fun t ht => hd1' t (hreg t (by linarith [ht.1]))
  have hζ : ζ₁ < ζ₂ := by linarith [hζ₁.2, hζ₂.1]
  obtain ⟨ζ₃, hζ₃, hs₃⟩ := exists_hasDerivAt_eq_slope φ₁ (fun t => K * (a₀ + b₀ * t) ^ (d - 2)) hζ
    (fun t ht => (hd2' t (hreg t (by linarith [ht.1, hζ₁.1]))).continuousAt.continuousWithinAt)
    fun t ht => hd2' t (hreg t (by linarith [ht.1, hζ₁.1]))
  simp only [add_sub_cancel_left, div_one] at hs₁ hs₂
  rw [show (m : ℝ) + 2 - (m + 1) = 1 by ring, div_one] at hs₂
  have hΔ : (n₂ : ℝ) - 2 * n₁ + n₀ = K * (a₀ + b₀ * ζ₃) ^ (d - 2) * (ζ₂ - ζ₁) := by
    rw [hn₀, hn₁, hn₂]
    have e1 : φ (m + 1) - φ m = φ₁ ζ₁ := hs₁.symm
    have e2 : φ (m + 2) - φ (m + 1) = φ₁ ζ₂ := hs₂.symm
    have e3 : φ₁ ζ₂ - φ₁ ζ₁ = K * (a₀ + b₀ * ζ₃) ^ (d - 2) * (ζ₂ - ζ₁) := by
      rw [hs₃]
      field_simp [sub_ne_zero.2 hζ.ne']
    simp only [hφ] at e1 e2
    rw [show (m : ℝ) + 2 = m + 2 from rfl] at e2
    linarith
  have hz3 : 0 < a₀ + b₀ * ζ₃ := hreg ζ₃ (by linarith [hζ₃.1, hζ₁.1])
  have hpow_pos : 0 < (a₀ + b₀ * ζ₃) ^ (d - 2) := rpow_pos_of_pos hz3 _
  have hpow_le : (a₀ + b₀ * ζ₃) ^ (d - 2) ≤ (a₀ + b₀ * m) ^ (d - 2) :=
    rpow_le_rpow_of_nonpos hmp (by nlinarith [hζ₃.1, hζ₁.1]) (by linarith)
  have hgap : ζ₂ - ζ₁ < 2 := by linarith [hζ₂.2, hζ₁.1]
  have hlo : 0 < (n₂ : ℝ) - 2 * n₁ + n₀ := by
    rw [hΔ]
    exact mul_pos (mul_pos hK0 hpow_pos) (by linarith)
  have hhi : (n₂ : ℝ) - 2 * n₁ + n₀ < 1 := by
    rw [hΔ]
    calc K * (a₀ + b₀ * ζ₃) ^ (d - 2) * (ζ₂ - ζ₁) ≤ K * (a₀ + b₀ * m) ^ (d - 2) * 2 := by
          have := mul_le_mul_of_nonneg_left hpow_le hK0.le
          nlinarith
      _ < 1 := by linarith
  have hint : ((n₂ : ℤ) - 2 * n₁ + n₀ : ℤ) = ((n₂ : ℝ) - 2 * n₁ + n₀ : ℝ) := by push_cast; ring
  rw [← hint] at hlo hhi
  have h1 : (0 : ℤ) < n₂ - 2 * n₁ + n₀ := by exact_mod_cast hlo
  have h2 : ((n₂ : ℤ) - 2 * n₁ + n₀ : ℤ) < 1 := by exact_mod_cast hhi
  omega

end Selberg.GapTwo

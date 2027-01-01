module

public import B0198.Arithmetic.RadiusThreshold

public section

namespace B0198.Arithmetic

open MeasureTheory NumberField Module Finset Units.dirichletUnitTheorem
open scoped Classical

universe u

variable {L : Type u} [Field L] [NumberField L]

theorem signatureBound {W : ℝ → ℂ} {A H : ℝ} {p : ℕ} {n : ℕ}
    (ha : 1 ≤ A) (h0 : W 0 = 0) (hw : ∀ x, A < x → W x = 0)
    (hh : 0 < H) (hH : ∀ x, ‖W x‖ ≤ H)
    {B : logSpace L → ℝ} {z : ℂ} {C : ℝ}
    (h : SignedEstimate B W z p C) (hc : 0 < C) (hn : finrank ℚ L = n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (K : Type u) [Field K] [NumberField K], placeCounts K = placeCounts L →
      ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ R : ℝ, 1 ≤ R →
        ‖weightedSum χ W (R ^ n)‖ * R ^ p ≤
          D * discriminantModulus χ.modulus ^ (p + 1) * R ^ n := by
  obtain ⟨B₀, z₀, C₀, hz, hc₀, hs⟩ := sharp_signed_estimate L
  obtain ⟨T, ht, ht'⟩ := radiusThreshold.{u} n hz hc₀
  obtain ⟨D₀, hd₀, hd₀'⟩ := idealCount_radius.{u} n (le_refl (1 : ℝ))
  obtain ⟨D, hd, hd'⟩ := idealCount_radius.{u} n ha
  let Q := (∫ t, B₀ t) / (∫ t, B t)
  have hq : 0 < Q := div_pos hs.2.2.1 h.2.2.1
  let J := 2 * D₀ / ‖z₀‖ * Q * C
  have hj : 0 < J := by unfold J; positivity
  refine ⟨(D * H + J) * T ^ (p + 1), by positivity, ?_⟩
  intro K _ _ he χ hχ R hr
  obtain ⟨e⟩ := placeEquiv_exists he
  have hK := e.degree_eq.trans hn
  let m := χ.modulus
  let R₀ := T * discriminantModulus m
  have hR₀ : 1 ≤ R₀ := one_le_mul_of_one_le_of_one_le ht (discriminantModulus_one _)
  have hp := one_pos.trans_le hr
  have hp₀ := one_pos.trans_le hR₀
  have hy : 0 < R ^ n := pow_pos hp _
  obtain ⟨h₁, h₂⟩ := ht' K hK m
  change residueRadius m ≤ R₀ at h₁
  rw [mul_assoc (D * H + J), ← mul_pow]
  change _ ≤ (D * H + J) * R₀ ^ (p + 1) * R ^ n
  rcases le_total R R₀ with hl | hl
  · have hb := (weightedSum_trivial χ (one_pos.trans_le ha) hy hw hH).trans
      (mul_le_mul_of_nonneg_right (hd' K hK.le R hr) hh.le)
    refine (mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le p)).trans ?_
    have he' : R ^ (p + 1) ≤ R₀ ^ (p + 1) := pow_le_pow_left₀ hp.le hl _
    calc
      _ = D * H * R ^ (p + 1) * R ^ n := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hj.le
  have := finite_rayClass m
  let := Fintype.ofFinite (RayClass m)
  have hD := hd₀' K hK.le R₀ hR₀
  rw [one_mul, ← hK] at hD
  have hM := total_rayMass_le (m := m) (hs.transfer e) hz hp₀ h₁ h₂ hD
  have eq : rayMass m (B ∘ e.logIsometry) = rayMass m (B₀ ∘ e.logIsometry) * Q := by
    rw [rayMass_compare m (hs.transfer e).2.2.1 (h.transfer e).2.2.1]
    unfold Q
    simp only [Function.comp_apply]
    rw [e.volume_logIsometry.integral_comp e.logIsometry.toHomeomorph.measurableEmbedding B₀,
      e.volume_logIsometry.integral_comp e.logIsometry.toHomeomorph.measurableEmbedding B]
  have hb := scaled_weightedSum_bound (h.transfer e) χ hχ hp (h₁.trans hl)
    (one_pos.trans_le ha) h0 hw
  rw [hK, eq, ← mul_assoc] at hb
  refine hb.trans ?_
  calc
    _ ≤ 2 * D₀ / ‖z₀‖ * R₀ * Q * C * R₀ ^ p * R ^ n := by
      have := rayMass_pos m (hs.transfer e).2.2.1
      have := residueRadius_pos m
      gcongr
    _ = J * R₀ ^ (p + 1) * R ^ n := by unfold J; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (mul_pos hd hh).le

end B0198.Arithmetic

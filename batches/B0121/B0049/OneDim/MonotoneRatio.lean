module

public import B0049.OneDim.Crossing
public import B0049.LogConcave.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace B0049

open MeasureTheory Real Set

section MLR

variable {I : Set ℝ} {ρ₁ r D : ℝ → ℝ}

theorem mean_le_of_monotone_ratio (hI : MeasurableSet I) (hρ₁ : ∀ t ∈ I, 0 ≤ ρ₁ t)
    (hr : MonotoneOn r I)
    (hD : MonotoneOn D I) (h₁ : IntegrableOn ρ₁ I) (h₂ : IntegrableOn (fun t ↦ r t * ρ₁ t) I)
    (hD₁ : IntegrableOn (fun t ↦ D t * ρ₁ t) I)
    (hD₂ : IntegrableOn (fun t ↦ D t * (r t * ρ₁ t)) I)
    (hZ₁ : 0 < ∫ t in I, ρ₁ t) (hZ₂ : 0 < ∫ t in I, r t * ρ₁ t) :
    (∫ t in I, D t * ρ₁ t) / ∫ t in I, ρ₁ t ≤
      (∫ t in I, D t * (r t * ρ₁ t)) / ∫ t in I, r t * ρ₁ t := by
  set Z₁ := ∫ t in I, ρ₁ t
  set Z₂ := ∫ t in I, r t * ρ₁ t
  set c := Z₂ / Z₁
  set δ : ℝ → ℝ := fun t ↦ ρ₁ t * (r t / Z₂ - 1 / Z₁) with hδ
  have hδint : IntegrableOn δ I := by
    have : δ = fun t ↦ Z₂⁻¹ * (r t * ρ₁ t) - Z₁⁻¹ * ρ₁ t := by
      ext t
      simp only [hδ]
      ring
    rw [this]
    exact (h₂.const_mul _).sub (h₁.const_mul _)
  have hDδint : IntegrableOn (fun t ↦ D t * δ t) I := by
    have : (fun t ↦ D t * δ t) = fun t ↦ Z₂⁻¹ * (D t * (r t * ρ₁ t)) - Z₁⁻¹ * (D t * ρ₁ t) := by
      ext t
      simp only [hδ]
      ring
    rw [this]
    exact (hD₂.const_mul _).sub (hD₁.const_mul _)
  have hδ0 : ∫ t in I, δ t = 0 := by
    have : δ = fun t ↦ Z₂⁻¹ * (r t * ρ₁ t) - Z₁⁻¹ * ρ₁ t := by
      ext t
      simp only [hδ]
      ring
    rw [this, integral_sub (h₂.const_mul _) (h₁.const_mul _), integral_const_mul,
      integral_const_mul, inv_mul_cancel₀ hZ₂.ne', inv_mul_cancel₀ hZ₁.ne', sub_self]
  have hgoal : (∫ t in I, D t * (r t * ρ₁ t)) / Z₂ - (∫ t in I, D t * ρ₁ t) / Z₁ =
      ∫ t in I, D t * δ t := by
    have : (fun t ↦ D t * δ t) = fun t ↦ Z₂⁻¹ * (D t * (r t * ρ₁ t)) - Z₁⁻¹ * (D t * ρ₁ t) := by
      ext t
      simp only [hδ]
      ring
    rw [this, integral_sub (hD₂.const_mul _) (hD₁.const_mul _), integral_const_mul,
      integral_const_mul, div_eq_inv_mul, div_eq_inv_mul]
  suffices h : 0 ≤ ∫ t in I, D t * δ t by linarith
  have hsignδ : ∀ t ∈ I, (r t < c → δ t ≤ 0) ∧ (c < r t → 0 ≤ δ t) := by
    intro t ht
    have e : r t / Z₂ - 1 / Z₁ = (r t - c) / Z₂ := by
      simp only [c]
      field_simp
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [hδ]
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos (hρ₁ t ht) (div_nonpos_of_nonpos_of_nonneg
        (by linarith) hZ₂.le)
    · simp only [hδ]
      rw [e]
      exact mul_nonneg (hρ₁ t ht) (div_nonneg (by linarith) hZ₂.le)
  set L := {t ∈ I | r t < c}
  set U := {t ∈ I | c < r t}
  have hLU : ∀ t ∈ L, ∀ u ∈ U, t < u := by
    intro t ht u hu
    by_contra h
    push Not at h
    have := hr hu.1 ht.1 h
    linarith [ht.2, hu.2]
  rcases L.eq_empty_or_nonempty with hL | hL
  · have hδnn : ∀ᵐ t ∂volume.restrict I, 0 ≤ δ t := by
      filter_upwards [ae_restrict_mem hI] with t ht
      rcases lt_or_ge c (r t) with h | h
      · exact (hsignδ t ht).2 h
      · have : r t = c := by
          rcases h.lt_or_eq with h' | h'
          · exact absurd (show t ∈ L from ⟨ht, h'⟩) (by simp [hL])
          · exact h'
        simp only [hδ]
        have e : r t / Z₂ - 1 / Z₁ = 0 := by
          rw [this]
          simp only [c]
          field_simp
          ring
        rw [e, mul_zero]
    have := ae_zero_of_sign hδint hδ0 (Or.inr hδnn)
    rw [integral_mul_eq_zero_of_ae this]
  rcases U.eq_empty_or_nonempty with hU | hU
  · have hδnp : ∀ᵐ t ∂volume.restrict I, δ t ≤ 0 := by
      filter_upwards [ae_restrict_mem hI] with t ht
      rcases lt_or_ge (r t) c with h | h
      · exact (hsignδ t ht).1 h
      · have : r t = c := by
          rcases h.lt_or_eq with h' | h'
          · exact absurd (show t ∈ U from ⟨ht, h'⟩) (by simp [hU])
          · exact h'.symm
        simp only [hδ]
        have e : r t / Z₂ - 1 / Z₁ = 0 := by
          rw [this]
          simp only [c]
          field_simp
          ring
        rw [e, mul_zero]
    have := ae_zero_of_sign hδint hδ0 (Or.inl hδnp)
    rw [integral_mul_eq_zero_of_ae this]
  obtain ⟨u₀, hu₀⟩ := hU
  have hbdd : BddAbove (D '' L) := ⟨D u₀, by
    rintro _ ⟨t, ht, rfl⟩
    exact hD ht.1 hu₀.1 (hLU t ht u₀ hu₀).le⟩
  set d₀ := sSup (D '' L)
  have hleft : ∀ t ∈ L, D t ≤ d₀ := fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩
  have hright : ∀ u ∈ U, d₀ ≤ D u := fun u hu ↦
    csSup_le (hL.image D) (by
      rintro _ ⟨t, ht, rfl⟩
      exact hD ht.1 hu.1 (hLU t ht u hu).le)
  have hprod : ∀ t ∈ I, 0 ≤ (D t - d₀) * δ t := by
    intro t ht
    rcases lt_trichotomy (r t) c with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hleft t ⟨ht, h⟩)) ((hsignδ t ht).1 h)
    · simp only [hδ]
      have e : r t / Z₂ - 1 / Z₁ = 0 := by
        rw [h]
        simp only [c]
        field_simp
        ring
      rw [e, mul_zero, mul_zero]
    · exact mul_nonneg (sub_nonneg.2 (hright t ⟨ht, h⟩)) ((hsignδ t ht).2 h)
  have h1 : 0 ≤ ∫ t in I, (D t - d₀) * δ t := setIntegral_nonneg hI hprod
  have h2 : ∫ t in I, (D t - d₀) * δ t = ∫ t in I, D t * δ t := by
    simp_rw [sub_mul]
    rw [integral_sub hDδint (hδint.const_mul _), integral_const_mul, hδ0, mul_zero, sub_zero]
  linarith

end MLR

section Crossing

theorem single_crossing_of_logConcave {I : Set ℝ} (hI : I.OrdConnected) {ρ q H : ℝ → ℝ}
    (hρ : ∀ t ∈ I, 0 < ρ t) (hq : LogConcaveOn I q) (hH : ConvexOn ℝ I H)
    (hρi : IntegrableOn ρ I) (hqρ : IntegrableOn (fun t ↦ q t * ρ t) I)
    (htρ : IntegrableOn (fun t ↦ t * ρ t) I) (htqρ : IntegrableOn (fun t ↦ t * (q t * ρ t)) I)
    (hHρ : IntegrableOn (fun t ↦ H t * ρ t) I) (hHqρ : IntegrableOn (fun t ↦ H t * (q t * ρ t)) I)
    (hmass : ∫ t in I, q t * ρ t = ∫ t in I, ρ t)
    (hcase : ∫ t in I, t * (q t * ρ t) = ∫ t in I, t * ρ t ∨
      (∫ t in I, t * ρ t ≤ ∫ t in I, t * (q t * ρ t) ∧ AntitoneOn H I)) :
    ∫ t in I, H t * (q t * ρ t) ≤ ∫ t in I, H t * ρ t := by
  set D : ℝ → ℝ := fun t ↦ q t * ρ t - ρ t with hDdef
  set J := {t ∈ I | 1 < q t}
  have hJ : J.OrdConnected := hq.ordConnected_superlevel hI zero_le_one
  have hDpos : ∀ t ∈ J, 0 < D t := fun t ht ↦ by
    simp only [hDdef]
    nlinarith [hρ t ht.1, ht.2]
  have hDneg : ∀ t ∈ I, t ∉ J → D t ≤ 0 := fun t ht htJ ↦ by
    have : q t ≤ 1 := by
      by_contra h
      exact htJ ⟨ht, not_le.1 h⟩
    simp only [hDdef]
    nlinarith [hρ t ht]
  have hDi : IntegrableOn D I := hqρ.sub hρi
  have htD : IntegrableOn (fun t ↦ t * D t) I := by
    have : (fun t ↦ t * D t) = fun t ↦ t * (q t * ρ t) - t * ρ t := by
      ext t
      simp only [hDdef]
      ring
    rw [this]
    exact htqρ.sub htρ
  have hHD : IntegrableOn (fun t ↦ H t * D t) I := by
    have : (fun t ↦ H t * D t) = fun t ↦ H t * (q t * ρ t) - H t * ρ t := by
      ext t
      simp only [hDdef]
      ring
    rw [this]
    exact hHqρ.sub hHρ
  have htDeq : ∫ t in I, t * D t = (∫ t in I, t * (q t * ρ t)) - ∫ t in I, t * ρ t := by
    rw [← integral_sub htqρ htρ]
    congr 1
    ext t
    simp only [hDdef]
    ring
  have h := single_crossing hI hJ (fun t ht ↦ ht.1) hDpos hDneg hH hDi htD hHD
    (by rw [integral_sub hqρ hρi, hmass, sub_self]) (by
      rcases hcase with h | h
      · exact Or.inl (by rw [htDeq, h, sub_self])
      · exact Or.inr ⟨by rw [htDeq]; linarith [h.1], h.2⟩)
  have : ∫ t in I, H t * D t = (∫ t in I, H t * (q t * ρ t)) - ∫ t in I, H t * ρ t := by
    rw [← integral_sub hHqρ hHρ]
    congr 1
    ext t
    simp only [hDdef]
    ring
  linarith

end Crossing

end B0049

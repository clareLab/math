module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.CompleteLatticeIntervals

@[expose] public section

namespace B0049

open MeasureTheory Set

section Chord

variable {I : Set ℝ} {H : ℝ → ℝ} {α β : ℝ}

theorem chord_point_eq (hab : α < β) {t : ℝ} :
    (β - t) / (β - α) * α + (t - α) / (β - α) * β = t := by
  have : β - α ≠ 0 := sub_ne_zero.2 hab.ne'
  field_simp
  ring

theorem chord_le (hH : ConvexOn ℝ I H) (hα : α ∈ I) (hβ : β ∈ I) (hab : α < β) {t : ℝ}
    (ht1 : α ≤ t) (ht2 : t ≤ β) :
    H t ≤ H α + (H β - H α) / (β - α) * (t - α) := by
  have hd : 0 < β - α := sub_pos.2 hab
  have h := hH.2 hα hβ (show (0 : ℝ) ≤ (β - t) / (β - α) from div_nonneg (by linarith) hd.le)
    (show (0 : ℝ) ≤ (t - α) / (β - α) from div_nonneg (by linarith) hd.le)
    (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [chord_point_eq hab] at h
  calc H t ≤ (β - t) / (β - α) * H α + (t - α) / (β - α) * H β := h
    _ = H α + (H β - H α) / (β - α) * (t - α) := by field_simp; ring

theorem chord_ge_right (hH : ConvexOn ℝ I H) (hα : α ∈ I) (hab : α < β) {t : ℝ} (ht : t ∈ I)
    (hbt : β < t) : H α + (H β - H α) / (β - α) * (t - α) ≤ H t := by
  have hd : 0 < β - α := sub_pos.2 hab
  have hd' : 0 < t - α := by linarith
  have h := hH.2 hα ht (show (0 : ℝ) ≤ (t - β) / (t - α) from div_nonneg (by linarith) hd'.le)
    (show (0 : ℝ) ≤ (β - α) / (t - α) from div_nonneg hd.le hd'.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have hp : (t - β) / (t - α) * α + (β - α) / (t - α) * t = β := by field_simp; ring
  rw [hp] at h
  have h2 : (t - α) * H β ≤ (t - β) * H α + (β - α) * H t := by
    have := mul_le_mul_of_nonneg_left h hd'.le
    have e : (t - α) * ((t - β) / (t - α) * H α + (β - α) / (t - α) * H t) =
        (t - β) * H α + (β - α) * H t := by field_simp
    linarith
  have e2 : (β - α) * (H α + (H β - H α) / (β - α) * (t - α)) =
      (β - α) * H α + (H β - H α) * (t - α) := by field_simp
  refine le_of_mul_le_mul_left ?_ hd
  rw [e2]
  nlinarith

theorem chord_ge_left (hH : ConvexOn ℝ I H) (hβ : β ∈ I) (hab : α < β) {t : ℝ} (ht : t ∈ I)
    (hta : t < α) : H α + (H β - H α) / (β - α) * (t - α) ≤ H t := by
  have hd : 0 < β - α := sub_pos.2 hab
  have hd' : 0 < β - t := by linarith
  have h := hH.2 ht hβ (show (0 : ℝ) ≤ (β - α) / (β - t) from div_nonneg hd.le hd'.le)
    (show (0 : ℝ) ≤ (α - t) / (β - t) from div_nonneg (by linarith) hd'.le) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have hp : (β - α) / (β - t) * t + (α - t) / (β - t) * β = α := by field_simp; ring
  rw [hp] at h
  have h2 : (β - t) * H α ≤ (β - α) * H t + (α - t) * H β := by
    have := mul_le_mul_of_nonneg_left h hd'.le
    have e : (β - t) * ((β - α) / (β - t) * H t + (α - t) / (β - t) * H β) =
        (β - α) * H t + (α - t) * H β := by field_simp
    linarith
  have e2 : (β - α) * (H α + (H β - H α) / (β - α) * (t - α)) =
      (β - α) * H α + (H β - H α) * (t - α) := by field_simp
  refine le_of_mul_le_mul_left ?_ hd
  rw [e2]
  nlinarith

end Chord

section Crossing

variable {I : Set ℝ} {D H : ℝ → ℝ}

theorem ae_zero_of_sign {g : ℝ → ℝ} (hg : IntegrableOn g I) (h0 : ∫ t in I, g t = 0)
    (hs : (∀ᵐ t ∂volume.restrict I, g t ≤ 0) ∨ (∀ᵐ t ∂volume.restrict I, 0 ≤ g t)) :
    ∀ᵐ t ∂volume.restrict I, g t = 0 := by
  rcases hs with hs | hs
  · have h1 : (fun t ↦ -g t) =ᵐ[volume.restrict I] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hg.neg).1
        (by simp only [Pi.neg_apply, integral_neg, h0, neg_zero])
      filter_upwards [hs] with t ht
      simpa using ht
    filter_upwards [h1] with t ht
    simpa using ht
  · have h1 : g =ᵐ[volume.restrict I] 0 := (integral_eq_zero_iff_of_nonneg_ae hs hg).1 h0
    filter_upwards [h1] with t ht
    simpa using ht

theorem ae_ne_point (c : ℝ) : ∀ᵐ t ∂volume.restrict I, t ≠ c := by
  have : volume.restrict I {c} = 0 :=
    Measure.restrict_apply (measurableSet_singleton c) ▸
      measure_mono_null inter_subset_left Real.volume_singleton
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with t ht
  simpa using ht

theorem ae_zero_of_mul_ae_zero {c : ℝ} (h : ∀ᵐ t ∂volume.restrict I, (t - c) * D t = 0) :
    ∀ᵐ t ∂volume.restrict I, D t = 0 := by
  filter_upwards [h, ae_ne_point c] with t ht htc
  rcases mul_eq_zero.1 ht with h1 | h1
  · exact absurd (sub_eq_zero.1 h1) htc
  · exact h1

theorem integral_mul_eq_zero_of_ae (hD : ∀ᵐ t ∂volume.restrict I, D t = 0) :
    ∫ t in I, H t * D t = 0 := by
  rw [integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
  · simp
  · filter_upwards [hD] with t ht
    simp [ht]

theorem single_crossing (hI : I.OrdConnected) {J : Set ℝ} (hJ : J.OrdConnected) (hJI : J ⊆ I)
    (hDpos : ∀ t ∈ J, 0 < D t) (hDneg : ∀ t ∈ I, t ∉ J → D t ≤ 0) (hH : ConvexOn ℝ I H)
    (hD : IntegrableOn D I) (htD : IntegrableOn (fun t ↦ t * D t) I)
    (hHD : IntegrableOn (fun t ↦ H t * D t) I) (hmass : ∫ t in I, D t = 0)
    (hcase : ∫ t in I, t * D t = 0 ∨ (0 ≤ ∫ t in I, t * D t ∧ AntitoneOn H I)) :
    ∫ t in I, H t * D t ≤ 0 := by
  have hIm : MeasurableSet I := hI.measurableSet
  have hshift : ∀ c : ℝ, ∫ t in I, (t - c) * D t = ∫ t in I, t * D t := by
    intro c
    simp_rw [sub_mul]
    rw [integral_sub htD (hD.const_mul c), integral_const_mul, hmass, mul_zero, sub_zero]
  have hshiftI : ∀ c : ℝ, IntegrableOn (fun t ↦ (t - c) * D t) I := fun c ↦ by
    simp_rw [sub_mul]
    exact htD.sub (hD.const_mul c)
  have htD0 : 0 ≤ ∫ t in I, t * D t := by
    rcases hcase with h | h
    · exact h.ge
    · exact h.1
  rcases J.eq_empty_or_nonempty with hJe | ⟨j₀, hj₀⟩
  · refine (integral_mul_eq_zero_of_ae (ae_zero_of_sign hD hmass (Or.inl ?_))).le
    filter_upwards [ae_restrict_mem hIm] with t ht
    exact hDneg t ht (by simp [hJe])
  by_cases hlow : ∃ a ∈ I, ∀ t ∈ J, a ≤ t
  · obtain ⟨a, haI, ha⟩ := hlow
    have hJb : BddBelow J := ⟨a, ha⟩
    set α := sInf J
    have hαI : α ∈ I := hI.out haI (hJI hj₀) ⟨le_csInf ⟨j₀, hj₀⟩ ha, csInf_le hJb hj₀⟩
    have hbelow : ∀ t, t < α → t ∉ J := fun t htα htJ ↦
      absurd (csInf_le hJb htJ) (not_le.2 htα)
    by_cases hup : ∃ b ∈ I, ∀ t ∈ J, t ≤ b
    · obtain ⟨b, hbI, hb⟩ := hup
      have hJa : BddAbove J := ⟨b, hb⟩
      set β := sSup J
      have hβI : β ∈ I := hI.out (hJI hj₀) hbI ⟨le_csSup hJa hj₀, csSup_le ⟨j₀, hj₀⟩ hb⟩
      have habove : ∀ t, β < t → t ∉ J := fun t hβt htJ ↦
        absurd (le_csSup hJa htJ) (not_le.2 hβt)
      have hinside : ∀ t, α < t → t < β → t ∈ J := by
        intro t h1 h2
        obtain ⟨j₁, hj₁, hj₁t⟩ := exists_lt_of_csInf_lt ⟨j₀, hj₀⟩ h1
        obtain ⟨j₂, hj₂, hj₂t⟩ := exists_lt_of_lt_csSup ⟨j₀, hj₀⟩ h2
        exact hJ.out hj₁ hj₂ ⟨hj₁t.le, hj₂t.le⟩
      have hαβ : α ≤ β := (csInf_le hJb hj₀).trans (le_csSup hJa hj₀)
      rcases hαβ.lt_or_eq with hlt | heq
      · set B := (H β - H α) / (β - α)
        set ℓ : ℝ → ℝ := fun t ↦ H α + B * (t - α)
        have hsign : ∀ᵐ t ∂volume.restrict I, (H t - ℓ t) * D t ≤ 0 := by
          filter_upwards [ae_restrict_mem hIm, ae_ne_point α, ae_ne_point β] with t ht htα htβ
          rcases lt_or_gt_of_ne htα with h1 | h1
          · exact mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.2 (chord_ge_left hH hβI hlt ht h1)) (hDneg t ht (hbelow t h1))
          · rcases lt_or_gt_of_ne htβ with h2 | h2
            · exact mul_nonpos_of_nonpos_of_nonneg
                (sub_nonpos.2 (chord_le hH hαI hβI hlt h1.le h2.le))
                (hDpos t (hinside t h1 h2)).le
            · exact mul_nonpos_of_nonneg_of_nonpos
                (sub_nonneg.2 (chord_ge_right hH hαI hlt ht h2)) (hDneg t ht (habove t h2))
        have hℓeq : (fun t ↦ ℓ t * D t) = fun t ↦ (H α - B * α) * D t + B * (t * D t) := by
          ext t
          simp only [ℓ]
          ring
        have hℓint : IntegrableOn (fun t ↦ ℓ t * D t) I := by
          rw [hℓeq]
          exact (hD.const_mul _).add (htD.const_mul _)
        have hℓ : ∫ t in I, ℓ t * D t = B * ∫ t in I, t * D t := by
          rw [hℓeq, integral_add (hD.const_mul _) (htD.const_mul _), integral_const_mul,
            integral_const_mul, hmass, mul_zero, zero_add]
        have hle : ∫ t in I, H t * D t ≤ ∫ t in I, ℓ t * D t := by
          have h3 : ∫ t in I, (H t - ℓ t) * D t ≤ 0 := integral_nonpos_of_ae hsign
          have h4 : ∫ t in I, (H t - ℓ t) * D t =
              (∫ t in I, H t * D t) - ∫ t in I, ℓ t * D t := by
            simp_rw [sub_mul]
            exact integral_sub hHD hℓint
          linarith
        refine hle.trans ?_
        rw [hℓ]
        rcases hcase with h | h
        · rw [h, mul_zero]
        · have hB : B ≤ 0 := div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.2 (h.2 hαI hβI hlt.le)) (sub_nonneg.2 hlt.le)
          exact mul_nonpos_of_nonpos_of_nonneg hB h.1
      · refine (integral_mul_eq_zero_of_ae (ae_zero_of_sign hD hmass (Or.inl ?_))).le
        filter_upwards [ae_restrict_mem hIm, ae_ne_point α] with t ht htα
        refine hDneg t ht fun htJ ↦ ?_
        rcases lt_or_gt_of_ne htα with h1 | h1
        · exact hbelow t h1 htJ
        · exact habove t (heq ▸ h1) htJ
    · push Not at hup
      have hin : ∀ t ∈ I, α < t → t ∈ J := by
        intro t ht h1
        obtain ⟨j₁, hj₁, hj₁t⟩ := exists_lt_of_csInf_lt ⟨j₀, hj₀⟩ h1
        obtain ⟨j₂, hj₂, hj₂t⟩ := hup t ht
        exact hJ.out hj₁ hj₂ ⟨hj₁t.le, hj₂t.le⟩
      rcases hcase with h | h
      · refine (integral_mul_eq_zero_of_ae (ae_zero_of_mul_ae_zero (c := α)
          (ae_zero_of_sign (hshiftI α) (by rw [hshift, h]) (Or.inr ?_)))).le
        filter_upwards [ae_restrict_mem hIm] with t ht
        rcases lt_trichotomy t α with h1 | h1 | h1
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (hDneg t ht (hbelow t h1))
        · simp [h1]
        · exact mul_nonneg (by linarith) (hDpos t (hin t ht h1)).le
      · have hsign : ∀ t ∈ I, (H t - H α) * D t ≤ 0 := by
          intro t ht
          rcases lt_trichotomy t α with h1 | h1 | h1
          · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (h.2 ht hαI h1.le))
              (hDneg t ht (hbelow t h1))
          · simp [h1]
          · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (h.2 hαI ht h1.le))
              (hDpos t (hin t ht h1)).le
        have h3 : ∫ t in I, (H t - H α) * D t ≤ 0 :=
          setIntegral_nonpos hIm fun t ht ↦ hsign t ht
        have h4 : ∫ t in I, (H t - H α) * D t = ∫ t in I, H t * D t := by
          simp_rw [sub_mul]
          rw [integral_sub hHD (hD.const_mul _), integral_const_mul, hmass, mul_zero, sub_zero]
        linarith
  · push Not at hlow
    by_cases hup : ∃ b ∈ I, ∀ t ∈ J, t ≤ b
    · obtain ⟨b, hbI, hb⟩ := hup
      have hJa : BddAbove J := ⟨b, hb⟩
      set β := sSup J
      have hin : ∀ t ∈ I, t < β → t ∈ J := by
        intro t ht h2
        obtain ⟨j₁, hj₁, hj₁t⟩ := hlow t ht
        obtain ⟨j₂, hj₂, hj₂t⟩ := exists_lt_of_lt_csSup ⟨j₀, hj₀⟩ h2
        exact hJ.out hj₁ hj₂ ⟨hj₁t.le, hj₂t.le⟩
      have habove : ∀ t, β < t → t ∉ J := fun t hβt htJ ↦
        absurd (le_csSup hJa htJ) (not_le.2 hβt)
      have hsign : ∀ t ∈ I, (t - β) * D t ≤ 0 := by
        intro t ht
        rcases lt_trichotomy t β with h1 | h1 | h1
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hDpos t (hin t ht h1)).le
        · simp [h1]
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hDneg t ht (habove t h1))
      have h3 : ∫ t in I, (t - β) * D t ≤ 0 := setIntegral_nonpos hIm fun t ht ↦ hsign t ht
      have h0 : ∫ t in I, (t - β) * D t = 0 := le_antisymm h3 (by rw [hshift]; exact htD0)
      refine (integral_mul_eq_zero_of_ae (ae_zero_of_mul_ae_zero (c := β)
        (ae_zero_of_sign (hshiftI β) h0 (Or.inl ?_)))).le
      filter_upwards [ae_restrict_mem hIm] with t ht
      exact hsign t ht
    · push Not at hup
      refine (integral_mul_eq_zero_of_ae (ae_zero_of_sign hD hmass (Or.inr ?_))).le
      filter_upwards [ae_restrict_mem hIm] with t ht
      obtain ⟨j₁, hj₁, hj₁t⟩ := hlow t ht
      obtain ⟨j₂, hj₂, hj₂t⟩ := hup t ht
      exact (hDpos t (hJ.out hj₁ hj₂ ⟨hj₁t.le, hj₂t.le⟩)).le

end Crossing

end B0049

module

public import B0049.OneDim.Mills
public import B0049.OneDim.Crossing
public import B0049.LogConcave.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace B0084

open MeasureTheory Real Set B0049

theorem setIntegral_Ioi_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0))
    (hpos : ∀ t, 0 < t → 0 < f t) : 0 < ∫ t in Ioi 0, f t := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hpos t ht).le) hf]
  rw [inter_eq_right.2 fun t ht ↦ Function.mem_support.2 (hpos t ht).ne', Real.volume_Ioi]
  simp

theorem strictAnti_mills : StrictAnti mills := by
  intro s t hst
  have h := setIntegral_Ioi_pos
    (f := fun u ↦ exp (-u ^ 2 / 2 - s * u) - exp (-u ^ 2 / 2 - t * u))
    ((integrable_exp_quad s).sub (integrable_exp_quad t)).integrableOn
    (fun u hu ↦ sub_pos.2 (exp_lt_exp.2 (by nlinarith)))
  rw [integral_sub (integrable_exp_quad s).integrableOn (integrable_exp_quad t).integrableOn] at h
  unfold mills
  linarith

theorem strictConvexOn_mills : StrictConvexOn ℝ univ mills := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have key : ∀ u : ℝ, 0 < u → exp (-u ^ 2 / 2 - (a * x + b * y) * u) <
      a * exp (-u ^ 2 / 2 - x * u) + b * exp (-u ^ 2 / 2 - y * u) := by
    intro u hu
    have hpq : -u ^ 2 / 2 - x * u ≠ -u ^ 2 / 2 - y * u := by
      intro h
      apply hxy
      have h2 : x * u = y * u := by linarith
      exact mul_right_cancel₀ hu.ne' h2
    have h := strictConvexOn_exp.2 (mem_univ _) (mem_univ _) hpq ha hb hab
    simp only [smul_eq_mul] at h
    have e : -u ^ 2 / 2 - (a * x + b * y) * u =
        a * (-u ^ 2 / 2 - x * u) + b * (-u ^ 2 / 2 - y * u) := by
      linear_combination (u ^ 2 / 2) * hab
    rw [e]
    exact h
  have hx := (integrable_exp_quad x).integrableOn (s := Ioi 0)
  have hy := (integrable_exp_quad y).integrableOn (s := Ioi 0)
  have hz := (integrable_exp_quad (a * x + b * y)).integrableOn (s := Ioi 0)
  have hxy : IntegrableOn (fun u ↦ a * exp (-u ^ 2 / 2 - x * u) + b * exp (-u ^ 2 / 2 - y * u))
      (Ioi 0) := (hx.const_mul a).add (hy.const_mul b)
  have h := setIntegral_Ioi_pos
    (f := fun u ↦ a * exp (-u ^ 2 / 2 - x * u) + b * exp (-u ^ 2 / 2 - y * u) -
      exp (-u ^ 2 / 2 - (a * x + b * y) * u))
    (hxy.sub hz) (fun u hu ↦ sub_pos.2 (key u hu))
  rw [integral_sub hxy hz,
    integral_add (hx.const_mul a) (hy.const_mul b), integral_const_mul,
    integral_const_mul] at h
  simp only [smul_eq_mul, mills]
  linarith

section Chord

variable {I : Set ℝ} {H : ℝ → ℝ} {α β : ℝ}

theorem chord_lt (hH : StrictConvexOn ℝ I H) (hα : α ∈ I) (hβ : β ∈ I) (hab : α < β) {t : ℝ}
    (ht1 : α < t) (ht2 : t < β) :
    H t < H α + (H β - H α) / (β - α) * (t - α) := by
  have hd : 0 < β - α := sub_pos.2 hab
  have h := hH.2 hα hβ hab.ne (show (0 : ℝ) < (β - t) / (β - α) from div_pos (by linarith) hd)
    (show (0 : ℝ) < (t - α) / (β - α) from div_pos (by linarith) hd) (by field_simp; ring)
  simp only [smul_eq_mul] at h
  rw [chord_point_eq hab] at h
  calc H t < (β - t) / (β - α) * H α + (t - α) / (β - α) * H β := h
    _ = H α + (H β - H α) / (β - α) * (t - α) := by field_simp; ring

theorem chord_lt_right (hH : StrictConvexOn ℝ I H) (hα : α ∈ I) (hab : α < β) {t : ℝ}
    (ht : t ∈ I) (hbt : β < t) : H α + (H β - H α) / (β - α) * (t - α) < H t := by
  have hd : 0 < β - α := sub_pos.2 hab
  have hd' : 0 < t - α := by linarith
  have h := hH.2 hα ht (by linarith : α ≠ t)
    (show (0 : ℝ) < (t - β) / (t - α) from div_pos (by linarith) hd')
    (show (0 : ℝ) < (β - α) / (t - α) from div_pos hd hd') (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have hp : (t - β) / (t - α) * α + (β - α) / (t - α) * t = β := by field_simp; ring
  rw [hp] at h
  have h2 : (t - α) * H β < (t - β) * H α + (β - α) * H t := by
    have := mul_lt_mul_of_pos_left h hd'
    have e : (t - α) * ((t - β) / (t - α) * H α + (β - α) / (t - α) * H t) =
        (t - β) * H α + (β - α) * H t := by field_simp
    linarith
  have e2 : (β - α) * (H α + (H β - H α) / (β - α) * (t - α)) =
      (β - α) * H α + (H β - H α) * (t - α) := by field_simp
  refine lt_of_mul_lt_mul_left ?_ hd.le
  rw [e2]
  nlinarith

theorem chord_lt_left (hH : StrictConvexOn ℝ I H) (hβ : β ∈ I) (hab : α < β) {t : ℝ}
    (ht : t ∈ I) (hta : t < α) : H α + (H β - H α) / (β - α) * (t - α) < H t := by
  have hd : 0 < β - α := sub_pos.2 hab
  have hd' : 0 < β - t := by linarith
  have h := hH.2 ht hβ (by linarith : t ≠ β)
    (show (0 : ℝ) < (β - α) / (β - t) from div_pos hd hd')
    (show (0 : ℝ) < (α - t) / (β - t) from div_pos (by linarith) hd') (by field_simp; ring)
  simp only [smul_eq_mul] at h
  have hp : (β - α) / (β - t) * t + (α - t) / (β - t) * β = α := by field_simp; ring
  rw [hp] at h
  have h2 : (β - t) * H α < (β - α) * H t + (α - t) * H β := by
    have := mul_lt_mul_of_pos_left h hd'
    have e : (β - t) * ((β - α) / (β - t) * H t + (α - t) / (β - t) * H β) =
        (β - α) * H t + (α - t) * H β := by field_simp
    linarith
  have e2 : (β - α) * (H α + (H β - H α) / (β - α) * (t - α)) =
      (β - α) * H α + (H β - H α) * (t - α) := by field_simp
  refine lt_of_mul_lt_mul_left ?_ hd.le
  rw [e2]
  nlinarith

end Chord

section Crossing

variable {I : Set ℝ} {D H : ℝ → ℝ}

theorem ae_eq_zero_of_mul_nonpos {w : ℝ → ℝ} (hwD : IntegrableOn (fun t ↦ w t * D t) I)
    (hint : 0 ≤ ∫ t in I, w t * D t) (hs : ∀ᵐ t ∂volume.restrict I, w t * D t ≤ 0)
    (hw : ∀ᵐ t ∂volume.restrict I, w t ≠ 0) : ∀ᵐ t ∂volume.restrict I, D t = 0 := by
  have h0 : ∫ t in I, w t * D t = 0 := le_antisymm (integral_nonpos_of_ae hs) hint
  filter_upwards [ae_zero_of_sign hwD h0 (Or.inl hs), hw] with t h1 h2
  exact (mul_eq_zero.1 h1).resolve_left h2

theorem ae_eq_zero_of_crossing (hI : I.OrdConnected) {J : Set ℝ} (hJ : J.OrdConnected)
    (hJI : J ⊆ I) (hDpos : ∀ t ∈ J, 0 < D t) (hDneg : ∀ t ∈ I, t ∉ J → D t ≤ 0)
    (hH : StrictConvexOn ℝ I H) (hHa : StrictAntiOn H I) (hD : IntegrableOn D I)
    (htD : IntegrableOn (fun t ↦ t * D t) I) (hHD : IntegrableOn (fun t ↦ H t * D t) I)
    (hmass : ∫ t in I, D t = 0) (hmean : 0 ≤ ∫ t in I, t * D t)
    (heq : ∫ t in I, H t * D t = 0) : ∀ᵐ t ∂volume.restrict I, D t = 0 := by
  have hIm : MeasurableSet I := hI.measurableSet
  have hshift : ∀ c : ℝ, ∫ t in I, (t - c) * D t = ∫ t in I, t * D t := by
    intro c
    simp_rw [sub_mul]
    rw [integral_sub htD (hD.const_mul c), integral_const_mul, hmass, mul_zero, sub_zero]
  have hshiftI : ∀ c : ℝ, IntegrableOn (fun t ↦ (t - c) * D t) I := fun c ↦ by
    simp_rw [sub_mul]
    exact htD.sub (hD.const_mul c)
  have hHshift : ∀ c : ℝ, ∫ t in I, (H t - c) * D t = 0 := by
    intro c
    simp_rw [sub_mul]
    rw [integral_sub hHD (hD.const_mul c), integral_const_mul, hmass, mul_zero, sub_zero, heq]
  have hHshiftI : ∀ c : ℝ, IntegrableOn (fun t ↦ (H t - c) * D t) I := fun c ↦ by
    simp_rw [sub_mul]
    exact hHD.sub (hD.const_mul c)
  rcases J.eq_empty_or_nonempty with hJe | ⟨j₀, hj₀⟩
  · refine ae_zero_of_sign hD hmass (Or.inl ?_)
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
      rcases hαβ.lt_or_eq with hlt | heq'
      · set B := (H β - H α) / (β - α)
        have hB : B ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (hHa.antitoneOn hαI hβI hlt.le)) (sub_nonneg.2 hlt.le)
        set ℓ : ℝ → ℝ := fun t ↦ H α + B * (t - α)
        have hℓeq : (fun t ↦ (H t - ℓ t) * D t) =
            fun t ↦ H t * D t - ((H α - B * α) * D t + B * (t * D t)) := by
          ext t
          simp only [ℓ]
          ring
        have hlin : IntegrableOn (fun t ↦ (H α - B * α) * D t + B * (t * D t)) I :=
          (hD.const_mul _).add (htD.const_mul _)
        have hwint : IntegrableOn (fun t ↦ (H t - ℓ t) * D t) I := by
          rw [hℓeq]
          exact hHD.sub hlin
        have hwval : ∫ t in I, (H t - ℓ t) * D t = -(B * ∫ t in I, t * D t) := by
          rw [hℓeq, integral_sub hHD hlin,
            integral_add (hD.const_mul _) (htD.const_mul _), integral_const_mul,
            integral_const_mul, hmass, heq]
          ring
        refine ae_eq_zero_of_mul_nonpos hwint
          (by rw [hwval]; exact neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hB hmean)) ?_ ?_
        · filter_upwards [ae_restrict_mem hIm, ae_ne_point α, ae_ne_point β] with t ht htα htβ
          rcases lt_or_gt_of_ne htα with h1 | h1
          · exact mul_nonpos_of_nonneg_of_nonpos
              (sub_nonneg.2 (chord_lt_left hH hβI hlt ht h1).le) (hDneg t ht (hbelow t h1))
          · rcases lt_or_gt_of_ne htβ with h2 | h2
            · exact mul_nonpos_of_nonpos_of_nonneg
                (sub_nonpos.2 (chord_lt hH hαI hβI hlt h1 h2).le)
                (hDpos t (hinside t h1 h2)).le
            · exact mul_nonpos_of_nonneg_of_nonpos
                (sub_nonneg.2 (chord_lt_right hH hαI hlt ht h2).le) (hDneg t ht (habove t h2))
        · filter_upwards [ae_restrict_mem hIm, ae_ne_point α, ae_ne_point β] with t ht htα htβ
          rcases lt_or_gt_of_ne htα with h1 | h1
          · exact (sub_pos.2 (chord_lt_left hH hβI hlt ht h1)).ne'
          · rcases lt_or_gt_of_ne htβ with h2 | h2
            · exact (sub_neg.2 (chord_lt hH hαI hβI hlt h1 h2)).ne
            · exact (sub_pos.2 (chord_lt_right hH hαI hlt ht h2)).ne'
      · refine ae_zero_of_sign hD hmass (Or.inl ?_)
        filter_upwards [ae_restrict_mem hIm, ae_ne_point α] with t ht htα
        refine hDneg t ht fun htJ ↦ ?_
        rcases lt_or_gt_of_ne htα with h1 | h1
        · exact hbelow t h1 htJ
        · exact habove t (heq' ▸ h1) htJ
    · push Not at hup
      have hin : ∀ t ∈ I, α < t → t ∈ J := by
        intro t ht h1
        obtain ⟨j₁, hj₁, hj₁t⟩ := exists_lt_of_csInf_lt ⟨j₀, hj₀⟩ h1
        obtain ⟨j₂, hj₂, hj₂t⟩ := hup t ht
        exact hJ.out hj₁ hj₂ ⟨hj₁t.le, hj₂t.le⟩
      refine ae_eq_zero_of_mul_nonpos (hHshiftI (H α)) (hHshift (H α)).ge ?_ ?_
      · filter_upwards [ae_restrict_mem hIm] with t ht
        rcases lt_trichotomy t α with h1 | h1 | h1
        · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hHa.antitoneOn ht hαI h1.le))
            (hDneg t ht (hbelow t h1))
        · simp [h1]
        · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hHa.antitoneOn hαI ht h1.le))
            (hDpos t (hin t ht h1)).le
      · filter_upwards [ae_restrict_mem hIm, ae_ne_point α] with t ht htα
        rcases lt_or_gt_of_ne htα with h1 | h1
        · exact (sub_pos.2 (hHa ht hαI h1)).ne'
        · exact (sub_neg.2 (hHa hαI ht h1)).ne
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
      refine ae_eq_zero_of_mul_nonpos (hshiftI β) (by rw [hshift]; exact hmean) ?_ ?_
      · filter_upwards [ae_restrict_mem hIm] with t ht
        rcases lt_trichotomy t β with h1 | h1 | h1
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hDpos t (hin t ht h1)).le
        · simp [h1]
        · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (hDneg t ht (habove t h1))
      · filter_upwards [ae_ne_point β] with t htβ
        exact sub_ne_zero.2 htβ
    · push Not at hup
      refine ae_zero_of_sign hD hmass (Or.inr ?_)
      filter_upwards [ae_restrict_mem hIm] with t ht
      obtain ⟨j₁, hj₁, hj₁t⟩ := hlow t ht
      obtain ⟨j₂, hj₂, hj₂t⟩ := hup t ht
      exact (hDpos t (hJ.out hj₁ hj₂ ⟨hj₁t.le, hj₂t.le⟩)).le

theorem ae_eq_one_of_crossing (hI : I.OrdConnected) {ρ q : ℝ → ℝ}
    (hρ : ∀ t ∈ I, 0 < ρ t) (hq : LogConcaveOn I q) (hH : StrictConvexOn ℝ I H)
    (hHa : StrictAntiOn H I) (hρi : IntegrableOn ρ I)
    (hqρ : IntegrableOn (fun t ↦ q t * ρ t) I) (htρ : IntegrableOn (fun t ↦ t * ρ t) I)
    (htqρ : IntegrableOn (fun t ↦ t * (q t * ρ t)) I)
    (hHρ : IntegrableOn (fun t ↦ H t * ρ t) I)
    (hHqρ : IntegrableOn (fun t ↦ H t * (q t * ρ t)) I)
    (hmass : ∫ t in I, q t * ρ t = ∫ t in I, ρ t)
    (hmean : ∫ t in I, t * ρ t ≤ ∫ t in I, t * (q t * ρ t))
    (heq : ∫ t in I, H t * (q t * ρ t) = ∫ t in I, H t * ρ t) :
    ∀ᵐ t ∂volume.restrict I, q t = 1 := by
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
  have htDe : (fun t ↦ t * D t) = fun t ↦ t * (q t * ρ t) - t * ρ t := by
    ext t
    simp only [hDdef]
    ring
  have hHDe : (fun t ↦ H t * D t) = fun t ↦ H t * (q t * ρ t) - H t * ρ t := by
    ext t
    simp only [hDdef]
    ring
  have h := ae_eq_zero_of_crossing hI hJ (fun t ht ↦ ht.1) hDpos hDneg hH hHa (hqρ.sub hρi)
    (by rw [htDe]; exact htqρ.sub htρ) (by rw [hHDe]; exact hHqρ.sub hHρ)
    (by rw [integral_sub hqρ hρi, hmass, sub_self])
    (by rw [htDe, integral_sub htqρ htρ]; linarith)
    (by rw [hHDe, integral_sub hHqρ hHρ, heq, sub_self])
  filter_upwards [h, ae_restrict_mem hI.measurableSet] with t ht hI'
  have h1 : (q t - 1) * ρ t = 0 := by
    simp only [hDdef] at ht
    linear_combination ht
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (hρ t hI').ne')

end Crossing

end B0084

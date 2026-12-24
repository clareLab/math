module

public import B0049.LogConcave.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace B0049

open MeasureTheory Real Set
open scoped ENNReal NNReal

theorem LogConcaveOn.measurable {f : ℝ → ℝ} (hf : LogConcaveOn univ f) : Measurable f := by
  refine measurable_of_Ioi fun r ↦ ?_
  rcases lt_or_ge r 0 with hr | hr
  · have : f ⁻¹' Ioi r = univ := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact lt_of_lt_of_le hr (hf.1 x (mem_univ x))
    rw [this]
    exact MeasurableSet.univ
  · have h := hf.ordConnected_superlevel ordConnected_univ hr
    have : f ⁻¹' Ioi r = {x ∈ univ | r < f x} := by
      ext x
      simp
    rw [this]
    exact h.measurableSet

theorem brunnMinkowski_edist {A B C : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hC : ∀ a ∈ A, ∀ b ∈ B, l * a + (1 - l) * b ∈ C)
    {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    (l.toNNReal : ℝ≥0∞) * edist a₁ a₂ + ((1 - l).toNNReal : ℝ≥0∞) * edist b₁ b₂ ≤ volume C := by
  set z₀ := l * a₁ + (1 - l) * b₁
  set z₁ := l * a₂ + (1 - l) * b₂
  have hz : z₀ ≤ z₁ := by
    have h1 : l * a₁ ≤ l * a₂ := mul_le_mul_of_nonneg_left ha hl0
    have h2 : (1 - l) * b₁ ≤ (1 - l) * b₂ := mul_le_mul_of_nonneg_left hb (by linarith)
    linarith
  have hsub : Icc z₀ z₁ ⊆ C := by
    intro z hzI
    rcases hz.lt_or_eq with hlt | heq
    · set τ := (z - z₀) / (z₁ - z₀)
      have hτ0 : 0 ≤ τ := div_nonneg (by linarith [hzI.1]) (by linarith)
      have hτ1 : τ ≤ 1 := (div_le_one (by linarith)).2 (by linarith [hzI.2])
      have hmemA : a₁ + τ * (a₂ - a₁) ∈ A := hA.out ha₁ ha₂
        ⟨by nlinarith, by nlinarith⟩
      have hmemB : b₁ + τ * (b₂ - b₁) ∈ B := hB.out hb₁ hb₂
        ⟨by nlinarith, by nlinarith⟩
      have := hC _ hmemA _ hmemB
      have e : l * (a₁ + τ * (a₂ - a₁)) + (1 - l) * (b₁ + τ * (b₂ - b₁)) = z := by
        have : τ * (z₁ - z₀) = z - z₀ := div_mul_cancel₀ _ (by linarith)
        simp only [z₀, z₁] at this ⊢
        linarith
      rwa [e] at this
    · have : z = z₀ := le_antisymm (heq ▸ hzI.2) hzI.1
      rw [this]
      exact hC _ ha₁ _ hb₁
  refine le_trans ?_ (measure_mono hsub)
  rw [Real.volume_Icc, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), neg_sub, neg_sub,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hl0,
    Real.coe_toNNReal _ (by linarith), ← ENNReal.ofReal_mul hl0,
    ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_add (mul_nonneg hl0 (by linarith)) (mul_nonneg (by linarith) (by linarith))]
  apply le_of_eq
  congr 1
  simp only [z₀, z₁]
  ring

theorem ediam_eq_iSup (A : Set ℝ) : Metric.ediam A = ⨆ p : A × A, edist (p.1 : ℝ) p.2 := by
  apply le_antisymm
  · exact Metric.ediam_le fun x hx y hy ↦
      le_iSup (fun p : A × A ↦ edist (p.1 : ℝ) p.2) (⟨x, hx⟩, ⟨y, hy⟩)
  · exact iSup_le fun p ↦ Metric.edist_le_ediam_of_mem p.1.2 p.2.2

theorem brunnMinkowski_volume {A B C : Set ℝ} (hA : A.OrdConnected) (hB : B.OrdConnected)
    (hAne : A.Nonempty) (hBne : B.Nonempty) {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (hC : ∀ a ∈ A, ∀ b ∈ B, l * a + (1 - l) * b ∈ C) :
    (l.toNNReal : ℝ≥0∞) * volume A + ((1 - l).toNNReal : ℝ≥0∞) * volume B ≤ volume C := by
  have : Nonempty (A × A) := ⟨(⟨_, hAne.some_mem⟩, ⟨_, hAne.some_mem⟩)⟩
  have : Nonempty (B × B) := ⟨(⟨_, hBne.some_mem⟩, ⟨_, hBne.some_mem⟩)⟩
  refine le_trans (add_le_add (mul_le_mul_right (Real.volume_le_diam A) _)
    (mul_le_mul_right (Real.volume_le_diam B) _)) ?_
  rw [ediam_eq_iSup, ediam_eq_iSup, ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun p q ↦ ?_
  rcases le_total (p.1 : ℝ) p.2 with hp | hp <;> rcases le_total (q.1 : ℝ) q.2 with hq | hq
  · exact brunnMinkowski_edist hA hB hl0 hl1 hC p.1.2 p.2.2 q.1.2 q.2.2 hp hq
  · rw [edist_comm (q.1 : ℝ)]
    exact brunnMinkowski_edist hA hB hl0 hl1 hC p.1.2 p.2.2 q.2.2 q.1.2 hp hq
  · rw [edist_comm (p.1 : ℝ)]
    exact brunnMinkowski_edist hA hB hl0 hl1 hC p.2.2 p.1.2 q.1.2 q.2.2 hp hq
  · rw [edist_comm (p.1 : ℝ), edist_comm (q.1 : ℝ)]
    exact brunnMinkowski_edist hA hB hl0 hl1 hC p.2.2 p.1.2 q.2.2 q.1.2 hp hq

theorem lintegral_eq_Ioo_of_le_one {f : ℝ → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfm : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (f x) = ∫⁻ r in Ioo 0 1, volume {x | r < f x} := by
  rw [lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hf0) hfm.aemeasurable]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi zero_lt_one).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun x (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x ∈ Ici 1) ↦ not_le.2 hx.2 hx'
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have : ∫⁻ r in Ici (1 : ℝ), volume {x | r < f x} = 0 := by
    refine setLIntegral_eq_zero measurableSet_Ici fun r hr ↦ ?_
    have : {x | r < f x} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (hf1 x) hr
    rw [this, measure_empty]
    rfl
  rw [this, add_zero]

theorem prekopaLeindler_normalized {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : LogConcaveOn univ f) (hg : LogConcaveOn univ g) (hf1 : ∀ x, f x ≤ 1)
    (hg1 : ∀ x, g x ≤ 1) (hfs : ∀ r < 1, ∃ x, r < f x) (hgs : ∀ r < 1, ∃ x, r < g x)
    (hh0 : ∀ t, 0 ≤ h t) (hhm : Measurable h)
    (hfg : ∀ s t, f s ^ l * g t ^ (1 - l) ≤ h (l * s + (1 - l) * t)) :
    (l.toNNReal : ℝ≥0∞) * (∫⁻ s, ENNReal.ofReal (f s)) +
      ((1 - l).toNNReal : ℝ≥0∞) * ∫⁻ t, ENNReal.ofReal (g t) ≤ ∫⁻ s, ENNReal.ofReal (h s) := by
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ hf.1 x (mem_univ x)
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ hg.1 x (mem_univ x)
  rw [lintegral_eq_Ioo_of_le_one hf0 hf1 hf.measurable,
    lintegral_eq_Ioo_of_le_one hg0 hg1 hg.measurable,
    lintegral_eq_lintegral_meas_lt volume (ae_of_all _ hh0) hhm.aemeasurable]
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) 1 ⊆ Ioi 0))
  have hmf : Measurable (fun r : ℝ ↦ volume {x | r < f x}) :=
    Antitone.measurable fun _ _ hrs ↦ measure_mono fun _ hx ↦ lt_of_le_of_lt hrs hx
  rw [← lintegral_const_mul _ hmf, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    ← lintegral_add_left (hmf.const_mul _)]
  refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
  have hr0 : 0 ≤ r := hr.1.le
  have hAo : OrdConnected {x | r < f x} := by
    have := hf.ordConnected_superlevel ordConnected_univ hr0
    simpa using this
  have hBo : OrdConnected {x | r < g x} := by
    have := hg.ordConnected_superlevel ordConnected_univ hr0
    simpa using this
  obtain ⟨a, ha⟩ := hfs r hr.2
  obtain ⟨b, hb⟩ := hgs r hr.2
  exact brunnMinkowski_volume hAo hBo ⟨a, ha⟩ ⟨b, hb⟩ hl0.le hl1.le fun s hs t ht ↦
    lt_of_lt_of_le (lt_rpow_mul_rpow hr0 hs ht hl0 hl1) (hfg s t)

theorem exists_normalization {f : ℝ → ℝ} (hf : LogConcaveOn univ f) (hfb : BddAbove (range f))
    {x₀ : ℝ} (hx₀ : f x₀ ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ LogConcaveOn univ (fun x ↦ M⁻¹ * f x) ∧ (∀ x, M⁻¹ * f x ≤ 1) ∧
      ∀ r < 1, ∃ x, r < M⁻¹ * f x := by
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ hf.1 x (mem_univ x)
  set M := sSup (range f)
  have hM : 0 < M := lt_of_lt_of_le (lt_of_le_of_ne (hf0 x₀) (Ne.symm hx₀))
    (le_csSup hfb ⟨x₀, rfl⟩)
  refine ⟨M, hM, hf.const_mul (inv_nonneg.2 hM.le), fun x ↦ ?_, fun r hr ↦ ?_⟩
  · rw [inv_mul_le_iff₀ hM, mul_one]
    exact le_csSup hfb ⟨x, rfl⟩
  · rcases lt_or_ge r 0 with hr0 | hr0
    · exact ⟨x₀, lt_of_lt_of_le hr0 (mul_nonneg (inv_nonneg.2 hM.le) (hf0 x₀))⟩
    · have : r * M < M := by nlinarith
      obtain ⟨y, ⟨x, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (range_nonempty f) this
      refine ⟨x, ?_⟩
      rw [lt_inv_mul_iff₀ hM, mul_comm]
      exact hy

theorem lintegral_ofReal_const_mul {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M) :
    ∫⁻ x, ENNReal.ofReal (f x) = ENNReal.ofReal M * ∫⁻ x, ENNReal.ofReal (M⁻¹ * f x) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  ext x
  rw [← ENNReal.ofReal_mul hM.le, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]

theorem prekopaLeindler_one {f g h : ℝ → ℝ} {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : LogConcaveOn univ f) (hg : LogConcaveOn univ g) (hfb : BddAbove (range f))
    (hgb : BddAbove (range g)) (hh0 : ∀ t, 0 ≤ h t) (hhm : Measurable h)
    (hfg : ∀ s t, f s ^ l * g t ^ (1 - l) ≤ h (l * s + (1 - l) * t)) :
    (∫⁻ s, ENNReal.ofReal (f s)) ^ l * (∫⁻ t, ENNReal.ofReal (g t)) ^ (1 - l) ≤
      ∫⁻ s, ENNReal.ofReal (h s) := by
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ hf.1 x (mem_univ x)
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ hg.1 x (mem_univ x)
  by_cases hF : ∀ x, f x = 0
  · have : ∫⁻ s, ENNReal.ofReal (f s) = 0 := by simp [hF]
    rw [this, ENNReal.zero_rpow_of_pos hl0, zero_mul]
    exact zero_le
  by_cases hG : ∀ x, g x = 0
  · have : ∫⁻ s, ENNReal.ofReal (g s) = 0 := by simp [hG]
    rw [this, ENNReal.zero_rpow_of_pos (by linarith), mul_zero]
    exact zero_le
  push Not at hF hG
  obtain ⟨x₀, hx₀⟩ := hF
  obtain ⟨y₀, hy₀⟩ := hG
  obtain ⟨Mf, hMf, hfn, hf1, hfs⟩ := exists_normalization hf hfb hx₀
  obtain ⟨Mg, hMg, hgn, hg1, hgs⟩ := exists_normalization hg hgb hy₀
  set K := Mf ^ l * Mg ^ (1 - l)
  have hK : 0 < K := mul_pos (rpow_pos_of_pos hMf _) (rpow_pos_of_pos hMg _)
  have hnorm := prekopaLeindler_normalized (h := fun t ↦ K⁻¹ * h t) hl0 hl1 hfn hgn hf1 hg1 hfs
    hgs (fun t ↦ mul_nonneg (inv_nonneg.2 hK.le) (hh0 t)) (hhm.const_mul _) (fun s t ↦ by
      rw [Real.mul_rpow (inv_nonneg.2 hMf.le) (hf0 s), Real.mul_rpow (inv_nonneg.2 hMg.le) (hg0 t),
        Real.inv_rpow hMf.le, Real.inv_rpow hMg.le]
      calc (Mf ^ l)⁻¹ * f s ^ l * ((Mg ^ (1 - l))⁻¹ * g t ^ (1 - l))
          = K⁻¹ * (f s ^ l * g t ^ (1 - l)) := by
            simp only [K, mul_inv]
            ring
        _ ≤ K⁻¹ * h (l * s + (1 - l) * t) :=
            mul_le_mul_of_nonneg_left (hfg s t) (inv_nonneg.2 hK.le))
  have hamgm := ENNReal.geom_mean_le_arith_mean2_weighted l.toNNReal (1 - l).toNNReal
    (∫⁻ s, ENNReal.ofReal (Mf⁻¹ * f s)) (∫⁻ t, ENNReal.ofReal (Mg⁻¹ * g t)) (by
      rw [← Real.toNNReal_add hl0.le (by linarith)]
      simp)
  rw [Real.coe_toNNReal _ hl0.le, Real.coe_toNNReal _ (by linarith)] at hamgm
  rw [lintegral_ofReal_const_mul (f := f) hMf, lintegral_ofReal_const_mul (f := g) hMg,
    lintegral_ofReal_const_mul (f := h) hK,
    ENNReal.mul_rpow_of_nonneg _ _ hl0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
    ENNReal.ofReal_rpow_of_nonneg hMf.le hl0.le, ENNReal.ofReal_rpow_of_nonneg hMg.le (by linarith)]
  calc ENNReal.ofReal (Mf ^ l) * (∫⁻ s, ENNReal.ofReal (Mf⁻¹ * f s)) ^ l *
        (ENNReal.ofReal (Mg ^ (1 - l)) * (∫⁻ t, ENNReal.ofReal (Mg⁻¹ * g t)) ^ (1 - l))
      = ENNReal.ofReal K * ((∫⁻ s, ENNReal.ofReal (Mf⁻¹ * f s)) ^ l *
          (∫⁻ t, ENNReal.ofReal (Mg⁻¹ * g t)) ^ (1 - l)) := by
        rw [ENNReal.ofReal_mul (rpow_pos_of_pos hMf _).le]
        ring
    _ ≤ ENNReal.ofReal K * ∫⁻ s, ENNReal.ofReal (K⁻¹ * h s) :=
        mul_le_mul_right (hamgm.trans hnorm) _

end B0049

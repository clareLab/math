module

public import B0049.LogConcave.OneDim
public import B0049.OneDim.Phi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

noncomputable abbrev gaussPi (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi fun _ : Fin k ↦ gaussianReal 0 1

theorem integral_gaussPi_succ {k : ℕ} (f : (Fin (k + 1) → ℝ) → ℝ)
    (hf : Integrable f (gaussPi (k + 1))) :
    ∫ y, f y ∂gaussPi (k + 1) =
      ∫ s, ∫ y', f (Fin.cons s y') ∂gaussPi k ∂gaussianReal 0 1 := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) 0
  have h1 := hmp.symm.integral_comp' f
  have hint : Integrable (fun p ↦ f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 0).symm p))
      ((gaussianReal 0 1).prod (gaussPi k)) :=
    (hmp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hf
  rw [← h1, integral_prod _ hint]
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem logConcaveOn_phi : LogConcaveOn univ phi := by
  have h : LogConcaveOn univ (fun t : ℝ ↦ exp (-t ^ 2 / 2)) := by
    refine logConcaveOn_exp fun x _ y _ l hl0 hl1 ↦ ?_
    simp only [smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_pos hl0 (sub_pos.2 hl1)]
  exact h.const_mul (inv_nonneg.2 (Real.sqrt_nonneg _))

theorem logConcave_marginal_aux (k : ℕ) :
    ∀ {X : Type} [AddCommGroup X] [Module ℝ X] [MeasurableSpace X]
      {F : X × (Fin k → ℝ) → ℝ}, Measurable F → LogConcaveOn univ F → ∀ {C : ℝ},
      (∀ p, F p ≤ C) →
      LogConcaveOn univ (fun x ↦ ∫ y, F (x, y) ∂gaussPi k) ∧
        Measurable (fun x ↦ ∫ y, F (x, y) ∂gaussPi k) ∧
        ∀ x, ∫ y, F (x, y) ∂gaussPi k ≤ C := by
  induction k with
  | zero =>
    intro X _ _ _ F hFm hF C hC
    have hpi : gaussPi 0 = Measure.dirac (isEmptyElim : Fin 0 → ℝ) := Measure.pi_of_empty _
    have he : ∀ x, ∫ y, F (x, y) ∂gaussPi 0 = F (x, isEmptyElim) := fun x ↦ by
      rw [hpi, integral_dirac]
    simp only [he]
    refine ⟨hF.comp (fun x ↦ (x, isEmptyElim)) (fun x y l ↦ ?_) (mapsTo_univ _ _),
      hFm.comp (measurable_id.prodMk measurable_const), fun x ↦ hC _⟩
    exact Prod.ext (by simp) (funext fun j ↦ j.elim0)
  | succ k ih =>
    intro X _ _ _ F hFm hF C hC
    have hF0 : ∀ p, 0 ≤ F p := fun p ↦ hF.1 p (mem_univ p)
    set G : (X × ℝ) × (Fin k → ℝ) → ℝ := fun q ↦ F (q.1.1, Fin.cons q.1.2 q.2) with hG
    have hcons : Measurable fun q : (X × ℝ) × (Fin k → ℝ) ↦
        (Fin.cons q.1.2 q.2 : Fin (k + 1) → ℝ) := by
      refine measurable_pi_iff.2 fun j ↦ ?_
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [Fin.cons_zero]
        exact measurable_snd.comp measurable_fst
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp measurable_snd
    have hGm : Measurable G := hFm.comp ((measurable_fst.comp measurable_fst).prodMk hcons)
    have hGlc : LogConcaveOn univ G := hF.comp
      (fun q : (X × ℝ) × (Fin k → ℝ) ↦ ((q.1.1, Fin.cons q.1.2 q.2) : X × (Fin (k + 1) → ℝ)))
      (fun q r l ↦ by
        ext j
        · simp
        · refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp)
      (mapsTo_univ _ _)
    obtain ⟨hΨlc, hΨm, hΨC⟩ := ih (X := X × ℝ) hGm hGlc (C := C) (fun q ↦ hC _)
    set Ψ : X × ℝ → ℝ := fun p ↦ ∫ y', G (p, y') ∂gaussPi k with hΨ
    have hΨ0 : ∀ p, 0 ≤ Ψ p := fun p ↦ hΨlc.1 p (mem_univ p)
    have hint : ∀ x, Integrable (fun y ↦ F (x, y)) (gaussPi (k + 1)) := fun x ↦
      Integrable.of_bound (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        C (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (hF0 _)]
          exact hC _)
    have hΦ : ∀ x, ∫ y, F (x, y) ∂gaussPi (k + 1) = ∫ s, phi s * Ψ (x, s) := by
      intro x
      rw [integral_gaussPi_succ _ (hint x), integral_gaussianReal_eq]
      rfl
    have hH : LogConcaveOn univ (fun p : X × ℝ ↦ phi p.2 * Ψ p) :=
      (logConcaveOn_phi.comp (fun p : X × ℝ ↦ p.2) (fun _ _ _ ↦ rfl) (mapsTo_univ _ _)).mul hΨlc
    have hHint : ∀ x, Integrable (fun s ↦ phi s * Ψ (x, s)) := fun x ↦ by
      refine Integrable.mono' (integrable_phi.mul_const C)
        (measurable_phi.mul (hΨm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (ae_of_all _ fun s ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg s) (hΨ0 _))]
      exact mul_le_mul_of_nonneg_left (hΨC _) (phi_nonneg s)
    have hint' : ∀ x, ∫ s, phi s * Ψ (x, s) =
        (∫⁻ s, ENNReal.ofReal (phi s * Ψ (x, s))).toReal := fun x ↦
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun s ↦ mul_nonneg (phi_nonneg s) (hΨ0 _))
        (hHint x).aestronglyMeasurable
    simp only [hΦ]
    refine ⟨⟨fun x _ ↦ integral_nonneg fun s ↦ mul_nonneg (phi_nonneg s) (hΨ0 _),
      fun x₁ _ x₂ _ l hl0 hl1 ↦ ?_⟩, ?_, fun x ↦ ?_⟩
    · have hfb : ∀ x, BddAbove (range fun s ↦ phi s * Ψ (x, s)) := fun x ↦
        ⟨phi 0 * C, by
          rintro _ ⟨s, rfl⟩
          exact mul_le_mul (phi_le s) (hΨC _) (hΨ0 _) (phi_nonneg 0)⟩
      have hlcx : ∀ x, LogConcaveOn univ (fun s ↦ phi s * Ψ (x, s)) := fun x ↦
        hH.comp (fun s ↦ (x, s)) (fun s t l ↦ by
          refine Prod.ext ?_ rfl
          show x = l • x + (1 - l) • x
          rw [← add_smul]
          simp) (mapsTo_univ _ _)
      have hPL := prekopaLeindler_one hl0 hl1 (hlcx x₁) (hlcx x₂) (hfb x₁) (hfb x₂)
        (h := fun s ↦ phi s * Ψ (l • x₁ + (1 - l) • x₂, s))
        (fun s ↦ mul_nonneg (phi_nonneg s) (hΨ0 _))
        (measurable_phi.mul (hΨm.comp (measurable_const.prodMk measurable_id)))
        (fun s t ↦ by
          have := hH.2 (x₁, s) (mem_univ _) (x₂, t) (mem_univ _) l hl0 hl1
          simpa [smul_eq_mul] using this)
      have hfin : ∀ x, ∫⁻ s, ENNReal.ofReal (phi s * Ψ (x, s)) ≠ ⊤ := fun x ↦
        (hHint x).lintegral_lt_top.ne
      beta_reduce
      rw [hint', hint', hint', ENNReal.toReal_rpow, ENNReal.toReal_rpow,
        ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (hfin _) hPL
    · exact ((measurable_phi.comp measurable_snd).mul hΨm).stronglyMeasurable.integral_prod_right'
        |>.measurable
    · calc ∫ s, phi s * Ψ (x, s) ≤ ∫ s, phi s * C :=
            integral_mono (hHint x) (integrable_phi.mul_const C) fun s ↦
              mul_le_mul_of_nonneg_left (hΨC _) (phi_nonneg s)
        _ = C := by rw [integral_mul_const, integral_phi, one_mul]

end B0049

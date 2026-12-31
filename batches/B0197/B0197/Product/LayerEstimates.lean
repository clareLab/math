module

public import B0197.Product.LayerBounds

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology
open scoped ContDiff

noncomputable section

variable {k : ℕ}

theorem sq_setIntegral_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    (hs : μ s ≠ ⊤) {f : α → ℝ} (hf : AEStronglyMeasurable f (μ.restrict s))
    (hf2 : IntegrableOn (fun x => f x ^ 2) s μ) :
    (∫ x in s, |f x| ∂μ) ^ 2 ≤ μ.real s * ∫ x in s, f x ^ 2 ∂μ := by
  have h1 : IntegrableOn (fun _ => (1 : ℝ)) s μ := integrableOn_const hs
  have hI : IntegrableOn (fun x => |f x|) s μ := by
    refine Integrable.mono' ((hf2.add h1).div_const 2) hf.norm (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have := two_mul_le_add_sq |f x| 1
    rw [sq_abs] at this
    simp only [Pi.add_apply]
    linarith
  set I := ∫ x in s, |f x| ∂μ
  set J := ∫ x in s, f x ^ 2 ∂μ
  have hq : ∀ t : ℝ, 0 ≤ μ.real s * (t * t) + (-2 * I) * t + J := by
    intro t
    have e : ∫ x in s, (|f x| - t) ^ 2 ∂μ = μ.real s * (t * t) + (-2 * I) * t + J := by
      have e1 : (fun x => (|f x| - t) ^ 2) =
          fun x => f x ^ 2 + ((-2 * t) * |f x| + t * t) := by
        funext x
        rw [sub_sq, sq_abs]
        ring
      have h3 : IntegrableOn (fun x => -2 * t * |f x| + t * t) s μ :=
        (hI.const_mul (-2 * t)).add (integrableOn_const hs)
      rw [e1, integral_add hf2 h3,
        integral_add (hI.const_mul _) (integrableOn_const hs), integral_const_mul,
        setIntegral_const, smul_eq_mul]
      ring
    rw [← e]
    exact setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun x => sq_nonneg _)
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith

def rescaledCoord (r : ℝ) (ζ : Heis k) (w : CoordinateSpace k) : CoordinateTriple k :=
  coordEquiv k (rescaledPoint r ζ w)

theorem contDiff_rescaledCoord (r : ℝ) (ζ : Heis k) :
    ContDiff ℝ ∞ (rescaledCoord (k := k) r ζ) :=
  contDiff_coord_rescaledPoint r ζ

theorem volume_preimage_chart {r : ℝ} (hr : 0 < r) (x : Heis k) {S : Set (Heis k)}
    (hS : MeasurableSet S) :
    volume (chart r x ⁻¹' S) = ENNReal.ofReal (r ^ (2 * k + 2)) * volume S := by
  rw [← Measure.map_apply (measurable_chart r x) hS, map_chart hr]
  rfl

theorem indicator_chart_mul_abs_eq (S : Set (Heis k)) (r : ℝ) (x : Heis k) (b : Heis k → ℝ) :
    (fun z => S.indicator (fun _ => (1 : ℝ)) (chart r x z) * |b z|) =
      (chart r x ⁻¹' S).indicator fun z => |b z| := by
  funext z
  by_cases h : chart r x z ∈ S
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show z ∈ chart r x ⁻¹' S from h), one_mul]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show z ∉ chart r x ⁻¹' S from h),
      zero_mul]

theorem volume_preimage_chart_ne_top {r : ℝ} (hr : 0 < r) (x : Heis k) {S : Set (Heis k)}
    (hS : MeasurableSet S) (hSf : volume S ≠ ⊤) : volume (chart r x ⁻¹' S) ≠ ⊤ := by
  rw [volume_preimage_chart hr x hS]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSf

theorem integrable_indicator_chart_mul_abs {r : ℝ} (hr : 0 < r) (x : Heis k)
    {S : Set (Heis k)} (hS : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    Integrable fun z => S.indicator (fun _ => (1 : ℝ)) (chart r x z) * |b z| := by
  rw [indicator_chart_mul_abs_eq]
  have : IsFiniteMeasure (volume.restrict (chart r x ⁻¹' S)) :=
    isFiniteMeasure_restrict.2 (volume_preimage_chart_ne_top hr x hS hSf)
  exact IntegrableOn.integrable_indicator
    (((Lp.memLp b).restrict _).integrable one_le_two).abs ((measurable_chart r x) hS)

theorem integral_sq_eq_norm_sq (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    ∫ z, b z ^ 2 = ‖b‖ ^ 2 := by
  rw [← norm_toLp_sq (Lp.memLp b), Lp.toLp_coeFn]

theorem integral_indicator_chart_mul_abs_le {r : ℝ} (hr : 0 < r) (x : Heis k)
    {S : Set (Heis k)} (hS : MeasurableSet S) (hSf : volume S ≠ ⊤)
    (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    ∫ z, S.indicator (fun _ => (1 : ℝ)) (chart r x z) * |b z| ≤
      √(r ^ (2 * k + 2) * volume.real S) * ‖b‖ := by
  rw [indicator_chart_mul_abs_eq, integral_indicator ((measurable_chart r x) hS)]
  have hT := volume_preimage_chart_ne_top hr x hS hSf
  have h1 := sq_setIntegral_abs_le hT (Lp.aestronglyMeasurable b).restrict
    (Lp.memLp b).integrable_sq.integrableOn
  have h2 : ∫ z in chart r x ⁻¹' S, b z ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [← integral_sq_eq_norm_sq]
    exact setIntegral_le_integral (Lp.memLp b).integrable_sq (ae_of_all _ fun z => sq_nonneg _)
  have h3 : volume.real (chart r x ⁻¹' S) = r ^ (2 * k + 2) * volume.real S := by
    rw [measureReal_def, measureReal_def, volume_preimage_chart hr x hS, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have h4 : (∫ z in chart r x ⁻¹' S, |b z|) ^ 2 ≤
      (√(r ^ (2 * k + 2) * volume.real S) * ‖b‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg hr.le _) measureReal_nonneg), ← h3]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 measureReal_nonneg)
  exact (abs_le_of_sq_le_sq' h4 (by positivity)).2

theorem norm_iteratedFDeriv_layerComponent_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ))
    (m : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i : ℤ) (r : ℝ) (ζ : Heis k)
      (b : Lp ℝ 2 (volume : Measure (Heis k))) (w : CoordinateSpace k),
      0 < r → r ≤ scale i → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun w => layerComponent i p b (rescaledPoint r ζ w)) w‖ ≤
        ((scale i)⁻¹ * r) ^ m * M * ((scale i)⁻¹ ^ (k + 1) *
          ∫ z, (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * |b z|) := by
  obtain ⟨M, hM0, hM⟩ := norm_iteratedFDeriv_layerKernelCoord_le hk p m
  refine ⟨M, hM0, fun i r ζ b w hr hri hw => ?_⟩
  have : Fact (0 < k) := ⟨hk⟩
  have hs := scale_pos i
  have hc0 : 0 ≤ (scale i)⁻¹ * r := by positivity
  have hc1 : (scale i)⁻¹ * r ≤ 1 := by
    rw [inv_mul_le_iff₀ hs, mul_one]
    exact hri
  have hP := contDiff_rescaledCoord (k := k) r ζ
  have hL := measurableSet_layerSupport hk
  have hLf : volume (layerSupport k) ≠ ⊤ := (isCompact_layerSupport hk).measure_lt_top.ne
  change ‖iteratedFDeriv ℝ m
    (fun y => layerComponent i p b ((coordEquiv k).symm (rescaledCoord r ζ y))) w‖ ≤ _
  rw [layerComponent_comp_eq]
  set ind : Heis k → ℝ := fun z =>
    (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) * |b z| with hind
  have hint : Integrable ind := integrable_indicator_chart_mul_abs hs ζ hL hLf b
  have hint' : Integrable fun Z : CoordinateTriple k => ind ((coordEquiv k).symm Z) :=
    ((measurePreserving_coord.symm (coordMeasurableEquiv k)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hint
  refine (norm_iteratedFDeriv_integral_mul_le (contDiff_layerIntegrand i p hP)
    (locallyIntegrable_coord b) (layerIntegrand_support hk i p hP.continuous) m w
    (g := fun Z => ((scale i)⁻¹ * r) ^ m * M * ((scale i)⁻¹ ^ (k + 1) *
      ind ((coordEquiv k).symm Z))) ((hint'.const_mul _).const_mul _) fun Z => ?_).trans ?_
  · obtain ⟨A, hA⟩ : ∃ A : CoordinateTriple k,
        (coordEquiv k).symm A = chart (scale i) ζ ((coordEquiv k).symm Z) :=
      ⟨_, Equiv.symm_apply_apply _ _⟩
    have e : (fun w' => layerIntegrand i p (rescaledCoord r ζ) (w', Z)) =
        (scale i)⁻¹ ^ (k + 1) • ((fun v => layerKernelCoord p (v, A)) ∘
          scaleCoord ((scale i)⁻¹ * r)) := by
      funext w'
      simp only [layerIntegrand, layerKernelCoord, Function.comp_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [hA, show (coordEquiv k).symm (rescaledCoord r ζ w') = rescaledPoint r ζ w' from rfl,
        chart_rescaledPoint]
    have hK := contDiff_layerKernelCoord (k := k) p
    have hslice : ContDiff ℝ ∞ fun v => layerKernelCoord p (v, A) :=
      hK.comp (contDiff_id.prodMk contDiff_const)
    have hcomp : ContDiff ℝ ∞ ((fun v => layerKernelCoord p (v, A)) ∘
        scaleCoord ((scale i)⁻¹ * r)) := hslice.comp (scaleCoord _).contDiff
    rw [e, iteratedFDeriv_const_smul_apply
      ((hcomp.contDiffAt).of_le (natCast_le_infinity m)),
      ContinuousLinearMap.iteratedFDeriv_comp_right _ hslice w (natCast_le_infinity m),
      norm_smul]
    have h1 := (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ m (fun v => layerKernelCoord p (v, A))
        (scaleCoord ((scale i)⁻¹ * r) w)) fun _ => scaleCoord ((scale i)⁻¹ * r))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
    have h2 := hM (scaleCoord ((scale i)⁻¹ * r) w) A
      ((norm_scaleCoord_apply_le hc0 hc1 w).trans hw)
    have h3 : ‖(scaleCoord ((scale i)⁻¹ * r) : CoordinateSpace k →L[ℝ] CoordinateSpace k)‖ ^ m ≤
        ((scale i)⁻¹ * r) ^ m :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_scaleCoord_le hc0 hc1) m
    have hind0 : 0 ≤ (layerSupport k).indicator (fun _ => (1 : ℝ))
        ((coordEquiv k).symm A) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have h4 : ‖iteratedFDeriv ℝ m (fun v => layerKernelCoord p (v, A))
        (scaleCoord ((scale i)⁻¹ * r) w)‖ * ‖(scaleCoord ((scale i)⁻¹ * r) :
          CoordinateSpace k →L[ℝ] CoordinateSpace k)‖ ^ m ≤
        M * (layerSupport k).indicator (fun _ => (1 : ℝ)) ((coordEquiv k).symm A) *
          ((scale i)⁻¹ * r) ^ m :=
      mul_le_mul h2 h3 (pow_nonneg (norm_nonneg _) m) (mul_nonneg hM0 hind0)
    rw [hA] at h4
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ (scale i)⁻¹ ^ (k + 1) by positivity)]
    calc |b ((coordEquiv k).symm Z)| * ((scale i)⁻¹ ^ (k + 1) *
          ‖(iteratedFDeriv ℝ m (fun v => layerKernelCoord p (v, A))
            (scaleCoord ((scale i)⁻¹ * r) w)).compContinuousLinearMap
              fun _ => scaleCoord ((scale i)⁻¹ * r)‖) ≤
          |b ((coordEquiv k).symm Z)| * ((scale i)⁻¹ ^ (k + 1) *
            (M * (layerSupport k).indicator (fun _ => (1 : ℝ))
              (chart (scale i) ζ ((coordEquiv k).symm Z)) * ((scale i)⁻¹ * r) ^ m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h4) (by positivity))
            (abs_nonneg _)
      _ = ((scale i)⁻¹ * r) ^ m * M * ((scale i)⁻¹ ^ (k + 1) *
            ind ((coordEquiv k).symm Z)) := by
          simp only [hind]
          ring
  · rw [integral_const_mul, integral_const_mul, ← integral_heis_eq_coord]

end

end B0197

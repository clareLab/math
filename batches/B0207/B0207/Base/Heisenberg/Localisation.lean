module

public import B0207.Base.Heisenberg.ColumnDefect
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0207

open MeasureTheory Set Function Filter Topology
open scoped ContDiff ComplexOrder

noncomputable def leftConvolution (φ β : ℝ × ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  ∫ p, φ p * β (realHeisenbergMul (-p) x)

theorem leftConvolution_eq {φ β : ℝ × ℝ × ℝ → ℝ} (hβ : ∀ y, β (-y) = β y) (x : ℝ × ℝ × ℝ) :
    leftConvolution φ β x = ∫ w, φ (realHeisenbergMul x w) * β w := by
  rw [leftConvolution, ← integral_realHeisenbergMul_left x]
  congr 1
  funext w
  rw [neg_realHeisenbergMul, realHeisenbergMul_assoc, realHeisenbergMul_neg_self,
    realHeisenbergMul_zero, hβ]

theorem continuous_uncurry_leftConvolution {φ β G : ℝ × ℝ × ℝ → ℝ} (hφ : Continuous φ)
    (hβ : Continuous β) (hG : Continuous G) :
    Continuous (uncurry fun p x : ℝ × ℝ × ℝ => φ p * β (realHeisenbergMul (-p) x) * G x) :=
  ((hφ.comp continuous_fst).mul (hβ.comp (continuous_realHeisenbergMul.comp
    (continuous_fst.neg.prodMk continuous_snd)))).mul (hG.comp continuous_snd)

theorem hasCompactSupport_uncurry_leftConvolution {φ β : ℝ × ℝ × ℝ → ℝ}
    (hφ : HasCompactSupport φ) (hβ : HasCompactSupport β) (G : ℝ × ℝ × ℝ → ℝ) :
    HasCompactSupport
      (uncurry fun p x : ℝ × ℝ × ℝ => φ p * β (realHeisenbergMul (-p) x) * G x) := by
  refine HasCompactSupport.intro (hφ.isCompact.prod ((hφ.isCompact.prod hβ.isCompact).image
    continuous_realHeisenbergMul)) fun ⟨p, x⟩ hq => ?_
  show φ p * β (realHeisenbergMul (-p) x) * G x = 0
  by_contra h0
  have h1 : φ p ≠ 0 := fun h => h0 (by rw [h, zero_mul, zero_mul])
  have h2 : β (realHeisenbergMul (-p) x) ≠ 0 := fun h => h0 (by rw [h, mul_zero, zero_mul])
  refine hq ⟨subset_tsupport φ h1, (p, realHeisenbergMul (-p) x),
    ⟨subset_tsupport φ h1, subset_tsupport β h2⟩, ?_⟩
  have := realHeisenbergMul_neg_left (-p) x
  rwa [neg_neg] at this

theorem integral_leftConvolution_mul {φ β G : ℝ × ℝ × ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hG : Continuous G) :
    ∫ x, leftConvolution φ β x * G x =
      ∫ p, φ p * ∫ x, β (realHeisenbergMul (-p) x) * G x := by
  have h := integral_integral_swap_of_hasCompactSupport
    (continuous_uncurry_leftConvolution hφ hβ hG) (hasCompactSupport_uncurry_leftConvolution hφc
      hβc G) (μ := volume) (ν := volume)
  simp only [mul_assoc, integral_const_mul] at h
  rw [h]
  congr 1
  funext x
  rw [leftConvolution, ← integral_mul_const]
  congr 1
  funext p
  ring

theorem integrable_leftConvolution_mul {φ β G : ℝ × ℝ × ℝ → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hG : Continuous G) : Integrable fun x => leftConvolution φ β x * G x := by
  have hi : Integrable (uncurry fun p x : ℝ × ℝ × ℝ => φ p * β (realHeisenbergMul (-p) x) * G x)
      (volume.prod volume) :=
    (continuous_uncurry_leftConvolution hφ hβ hG).integrable_of_hasCompactSupport
      (hasCompactSupport_uncurry_leftConvolution hφc hβc G)
  have h := hi.integral_prod_right
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [uncurry_apply_pair, leftConvolution]
  rw [← integral_mul_const]

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {g : ℝ × ℝ × ℝ → StrongDual ℂ B} {L : ℝ}

theorem norm_le_one_of_sum_star_mul_le_one {u : Fin 2 → B} (hu : ∑ i, star (u i) * u i ≤ 1)
    (i : Fin 2) : ‖u i‖ ≤ 1 := by
  have h1 : star (u i) * u i ≤ ∑ j, star (u j) * u j :=
    Finset.single_le_sum (f := fun j => star (u j) * u j)
      (fun j _ => star_mul_self_nonneg (u j)) (Finset.mem_univ i)
  have h2 : ‖star (u i) * u i‖ ≤ 1 :=
    (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg _)).2 (h1.trans hu)
  rw [CStarRing.norm_star_mul_self] at h2
  nlinarith [norm_nonneg (u i)]

theorem norm_le_of_mem_heisenbergBox {a b : ℝ} {w : ℝ × ℝ × ℝ} (hw : w ∈ heisenbergBox a b) :
    ‖w‖ ≤ max a b := by
  rw [mem_heisenbergBox] at hw
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (hw.1.trans (le_max_left _ _))
    (max_le (hw.2.1.trans (le_max_left _ _)) (hw.2.2.trans (le_max_right _ _)))

theorem exists_localisation (hg : Continuous g) (hL0 : 0 ≤ L)
    (hL : ∀ i x t, ‖g (realHeisenbergMul x (horizontalPoint (t • standardBasis i))) - g x‖ ≤
      L * |t|) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℝ × ℝ × ℝ) (s : ℝ) (u : Fin 2 → B), 0 < s ∧ s ≤ 1 ∧ ∑ i, star (u i) * u i ≤ 1 ∧
      ∀ φ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        ∀ M : ℝ, (∀ x, φ x ≤ M) →
          (∀ x, x ∉ realHeisenbergMul p '' heisenbergBox s (s ^ 2) → φ x = 0) →
            columnDefect g (columnSupremum g) u φ ≤ ε * s ^ 4 * M := by
  set κ := columnSupremum g with hκdef
  have hκ0 : 0 ≤ κ := columnSupremum_nonneg hg hL0 hL
  have hκ : IsColumnBound g κ := isColumnBound_columnSupremum hg hL0 hL
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ε / 512 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨φ₀, hφ₀, hφ₀c, hφ₀0, hφ₀1, u, hu, hnear⟩ := exists_near_columnSupremum hg hL hδ
  have hu1 : ∀ i, ‖u i‖ ≤ 1 := norm_le_one_of_sum_star_mul_le_one hu
  have hμ₀ : columnDefect g κ u φ₀ ≤ δ := by
    rw [columnDefect, hφ₀1, mul_one]
    linarith
  set K' := (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => realHeisenbergMul q.1 (-q.2)) ''
    (tsupport φ₀ ×ˢ heisenbergBox 2 4) with hK'
  have hK'c : IsCompact K' := (hφ₀c.isCompact.prod (isCompact_heisenbergBox 2 4)).image
    (continuous_realHeisenbergMul.comp (continuous_fst.prodMk continuous_snd.neg))
  set V := volume.real K' with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set C := |κ| + 2 * L with hC
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (C * V + 1) := ⟨_, rfl⟩
  have hCV : 0 < C * V + 1 := by positivity
  have hη : 0 < η := by rw [hηdef]; positivity
  have hηCV : C * V * η ≤ δ := by
    have e : η * (C * V + 1) = δ := by rw [hηdef]; field_simp
    nlinarith
  have hGc : Continuous (uncurry fun (x w : ℝ × ℝ × ℝ) => φ₀ (realHeisenbergMul x w)) :=
    hφ₀.continuous.comp continuous_realHeisenbergMul
  obtain ⟨r, hr, hunif⟩ := exists_forall_dist_lt hGc hK'c 0 hη
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min 1 (r / 8) := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; exact lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := by rw [hsdef]; exact min_le_left _ _
  have hsr : s ≤ r / 8 := by rw [hsdef]; exact min_le_right _ _
  have hwsmall : ∀ w ∈ heisenbergBox (2 * s) (4 * s ^ 2), dist w 0 < r := fun w hw => by
    rw [dist_zero_right]
    refine (norm_le_of_mem_heisenbergBox hw).trans_lt ?_
    refine max_lt (by linarith) ?_
    nlinarith
  have hbox24 : heisenbergBox (2 * s) (4 * s ^ 2) ⊆ heisenbergBox 2 4 :=
    heisenbergBox_mono (by linarith) (by nlinarith)
  set β := heisenbergBoxBump s with hβdef
  have hβ : ContDiff ℝ ∞ β := contDiff_heisenbergBoxBump s
  have hβc : HasCompactSupport β := hasCompactSupport_heisenbergBoxBump hs
  have hβ0 : ∀ y, 0 ≤ β y := heisenbergBoxBump_nonneg s
  set Iβ := ∫ y, β y with hIβ
  have hIβ0 : 0 ≤ Iβ := integral_nonneg hβ0
  have hIβle : Iβ ≤ 128 * s ^ 4 := integral_heisenbergBoxBump_le hs
  have hnotK : ∀ x, x ∉ K' → ∀ w ∈ heisenbergBox 2 4, φ₀ (realHeisenbergMul x w) = 0 :=
    fun x hx w hw => by
      by_contra h0
      refine hx ⟨(realHeisenbergMul x w, w), ⟨subset_tsupport φ₀ h0, hw⟩, ?_⟩
      show realHeisenbergMul (realHeisenbergMul x w) (-w) = x
      exact realHeisenbergMul_neg_right w x
  have hzero24 : (0 : ℝ × ℝ × ℝ) ∈ heisenbergBox 2 4 := by
    rw [mem_heisenbergBox]
    simp
  have hpoint : ∀ x w, |(φ₀ (realHeisenbergMul x w) - φ₀ x) * β w| ≤ η * β w := fun x w => by
    rw [abs_mul, abs_of_nonneg (hβ0 w)]
    by_cases hw : w ∈ heisenbergBox (2 * s) (4 * s ^ 2)
    · refine mul_le_mul_of_nonneg_right ?_ (hβ0 w)
      by_cases hx : x ∈ K'
      · have := hunif x hx w (hwsmall w hw)
        rw [realHeisenbergMul_zero, Real.dist_eq] at this
        exact this.le
      · have h1 := hnotK x hx w (hbox24 hw)
        have h2 := hnotK x hx 0 hzero24
        rw [realHeisenbergMul_zero] at h2
        rw [h1, h2, sub_zero, abs_zero]
        exact hη.le
    · rw [hβdef, heisenbergBoxBump_eq_zero hs hw, mul_zero, mul_zero]
  have hint1 : ∀ x, Integrable fun w => φ₀ (realHeisenbergMul x w) * β w := fun x =>
    ((hφ₀.continuous.comp (contDiff_realHeisenbergMul_left x (n := 0)).continuous).mul
      hβ.continuous).integrable_of_hasCompactSupport (hβc.mul_left)
  have hint2 : ∀ x, Integrable fun w => φ₀ x * β w := fun x =>
    (hβ.continuous.integrable_of_hasCompactSupport hβc).const_mul _
  have hdiff : ∀ x, leftConvolution φ₀ β x - Iβ * φ₀ x =
      ∫ w, (φ₀ (realHeisenbergMul x w) - φ₀ x) * β w := fun x => by
    rw [leftConvolution_eq (heisenbergBoxBump_neg s), hIβ, mul_comm, ← integral_const_mul,
      ← integral_sub (hint1 x) (hint2 x)]
    congr 1
    funext w
    ring
  have herr : ∀ x, |leftConvolution φ₀ β x - Iβ * φ₀ x| ≤ η * Iβ := fun x => by
    rw [hdiff x, ← Real.norm_eq_abs]
    calc ‖∫ w, (φ₀ (realHeisenbergMul x w) - φ₀ x) * β w‖ ≤ ∫ w, η * β w :=
          norm_integral_le_of_norm_le ((hβ.continuous.integrable_of_hasCompactSupport
            hβc).const_mul η) (Eventually.of_forall fun w => by
              rw [Real.norm_eq_abs]; exact hpoint x w)
      _ = η * Iβ := integral_const_mul _ _
  have herr0 : ∀ x, x ∉ K' → leftConvolution φ₀ β x - Iβ * φ₀ x = 0 := fun x hx => by
    rw [hdiff x]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ heisenbergBox (2 * s) (4 * s ^ 2)
    · have h1 := hnotK x hx w (hbox24 hw)
      have h2 := hnotK x hx 0 hzero24
      rw [realHeisenbergMul_zero] at h2
      show (φ₀ (realHeisenbergMul x w) - φ₀ x) * β w = 0
      rw [h1, h2, sub_zero, zero_mul]
    · show (φ₀ (realHeisenbergMul x w) - φ₀ x) * β w = 0
      rw [hβdef, heisenbergBoxBump_eq_zero hs hw, mul_zero]
  have hGbound : ∀ t, t ≠ 0 → ∀ x, |differenceDefect g κ u t x| ≤ C := fun t ht x =>
    abs_differenceDefect_le hL hu1 ht x
  have hGc : ∀ t, Continuous (differenceDefect g κ u t) := continuous_differenceDefect hg κ u
  have hφ₀G : ∀ t, Integrable fun x => φ₀ x * differenceDefect g κ u t x := fun t =>
    (hφ₀.continuous.mul (hGc t)).integrable_of_hasCompactSupport hφ₀c.mul_right
  have hstep : ∀ t, t ≠ 0 → ∫ x, leftConvolution φ₀ β x * differenceDefect g κ u t x ≤
      Iβ * (∫ x, φ₀ x * differenceDefect g κ u t x) + δ * Iβ := fun t ht => by
    have hcG := integrable_leftConvolution_mul hφ₀.continuous hφ₀c hβ.continuous hβc (hGc t)
    have he : Integrable fun x => (leftConvolution φ₀ β x - Iβ * φ₀ x) *
        differenceDefect g κ u t x := by
      refine (hcG.sub ((hφ₀G t).const_mul Iβ)).congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      ring
    have e1 : ∫ x, leftConvolution φ₀ β x * differenceDefect g κ u t x =
        Iβ * (∫ x, φ₀ x * differenceDefect g κ u t x) +
          ∫ x, (leftConvolution φ₀ β x - Iβ * φ₀ x) * differenceDefect g κ u t x := by
      rw [← integral_const_mul, ← integral_add ((hφ₀G t).const_mul Iβ) he]
      congr 1
      funext x
      ring
    have hind : Integrable (K'.indicator fun _ => η * Iβ * C) :=
      (integrable_indicator_iff hK'c.measurableSet).2
        (integrableOn_const hK'c.measure_lt_top.ne)
    have e2 : ∫ x, (leftConvolution φ₀ β x - Iβ * φ₀ x) * differenceDefect g κ u t x ≤
        δ * Iβ := by
      calc ∫ x, (leftConvolution φ₀ β x - Iβ * φ₀ x) * differenceDefect g κ u t x ≤
            ∫ x, K'.indicator (fun _ => η * Iβ * C) x := by
            refine (le_abs_self _).trans ?_
            rw [← Real.norm_eq_abs]
            refine norm_integral_le_of_norm_le hind (Eventually.of_forall fun x => ?_)
            rw [Real.norm_eq_abs, abs_mul]
            by_cases hx : x ∈ K'
            · rw [indicator_of_mem hx]
              exact mul_le_mul (herr x) (hGbound t ht x) (abs_nonneg _) (by positivity)
            · rw [indicator_of_notMem hx, herr0 x hx, abs_zero, zero_mul]
        _ = η * Iβ * C * V := by
            rw [integral_indicator hK'c.measurableSet, setIntegral_const, smul_eq_mul,
              mul_comm]
        _ ≤ δ * Iβ := by nlinarith
    rw [e1]
    linarith
  set tn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with htn
  have htn0 : ∀ n, tn n ≠ 0 := fun n => by
    rw [htn]
    positivity
  have htlim : Tendsto tn atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => htn0 n⟩
  set βp : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ := fun p y => β (realHeisenbergMul (-p) y) with hβpdef
  have hβp : ∀ p, ContDiff ℝ ∞ (βp p) := fun p => hβ.comp (contDiff_realHeisenbergMul_left (-p))
  have hβpc : ∀ p, HasCompactSupport (βp p) := fun p =>
    hasCompactSupport_comp_realHeisenbergMul_left hβc (-p)
  have hIβp : ∀ p, ∫ y, βp p y = Iβ := fun p => integral_realHeisenbergMul_left (-p) β
  set F : ℕ → ℝ × ℝ × ℝ → ℝ := fun n p =>
    φ₀ p * ∫ x, βp p x * differenceDefect g κ u (tn n) x with hF
  set f : ℝ × ℝ × ℝ → ℝ := fun p => φ₀ p * columnDefect g κ u (βp p) with hf
  have hFm : ∀ n, AEStronglyMeasurable (F n) := fun n => by
    have hsm : StronglyMeasurable (uncurry fun p x : ℝ × ℝ × ℝ =>
        φ₀ p * β (realHeisenbergMul (-p) x) * differenceDefect g κ u (tn n) x) :=
      (continuous_uncurry_leftConvolution hφ₀.continuous hβ.continuous (hGc _)).stronglyMeasurable
    refine (hsm.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr
      (Eventually.of_forall fun p => ?_)
    simp only [uncurry_apply_pair, hF, hβpdef, mul_assoc]
    exact integral_const_mul _ _
  set bound : ℝ × ℝ × ℝ → ℝ := fun p => φ₀ p * (C * Iβ) with hbound
  have hbi : Integrable bound :=
    (hφ₀.continuous.integrable_of_hasCompactSupport hφ₀c).mul_const _
  have hFb : ∀ n p, ‖F n p‖ ≤ bound p := fun n p => by
    simp only [hF, hbound, norm_mul, Real.norm_of_nonneg (hφ₀0 p)]
    refine mul_le_mul_of_nonneg_left ?_ (hφ₀0 p)
    calc ‖∫ x, βp p x * differenceDefect g κ u (tn n) x‖ ≤ ∫ x, C * βp p x :=
          norm_integral_le_of_norm_le (((hβp p).continuous.integrable_of_hasCompactSupport
            (hβpc p)).const_mul C) (Eventually.of_forall fun x => by
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ0 _), mul_comm]
              exact mul_le_mul_of_nonneg_right (hGbound _ (htn0 n) x) (hβ0 _))
      _ = C * Iβ := by rw [integral_const_mul, hIβp]
  have hFlim : ∀ p, Tendsto (fun n => F n p) atTop (𝓝 (f p)) := fun p =>
    ((tendsto_integral_mul_differenceDefect hg κ u ((hβp p).of_le (by exact_mod_cast le_top))
      (hβpc p)).comp htlim).const_mul (φ₀ p)
  have hDCT := tendsto_integral_of_dominated_convergence bound hFm hbi
    (fun n => Eventually.of_forall (hFb n)) (Eventually.of_forall hFlim)
  have hFint : ∀ n, ∫ p, F n p = ∫ x, leftConvolution φ₀ β x * differenceDefect g κ u (tn n) x :=
    fun n => (integral_leftConvolution_mul hφ₀.continuous hφ₀c hβ.continuous hβc (hGc _)).symm
  have hlim2 : Tendsto (fun n => Iβ * (∫ x, φ₀ x * differenceDefect g κ u (tn n) x) + δ * Iβ)
      atTop (𝓝 (Iβ * columnDefect g κ u φ₀ + δ * Iβ)) :=
    (((tendsto_integral_mul_differenceDefect hg κ u (hφ₀.of_le (by exact_mod_cast le_top))
      hφ₀c).comp htlim).const_mul Iβ).add_const _
  have hfle : ∫ p, f p ≤ Iβ * columnDefect g κ u φ₀ + δ * Iβ :=
    le_of_tendsto_of_tendsto' hDCT hlim2 fun n => by
      rw [hFint n]
      exact hstep _ (htn0 n)
  have hfm : AEStronglyMeasurable f :=
    aestronglyMeasurable_of_tendsto_ae atTop hFm (Eventually.of_forall hFlim)
  have hfb : ∀ p, ‖f p‖ ≤ bound p := fun p =>
    le_of_tendsto ((hFlim p).norm) (Eventually.of_forall fun n => hFb n p)
  have hfi : Integrable f := hbi.mono' hfm (Eventually.of_forall hfb)
  have hfle' : ∫ p, f p ≤ 256 * δ * s ^ 4 := by
    have : Iβ * columnDefect g κ u φ₀ ≤ Iβ * δ := mul_le_mul_of_nonneg_left hμ₀ hIβ0
    nlinarith
  obtain ⟨p, hp⟩ : ∃ p, columnDefect g κ u (βp p) ≤ 512 * δ * s ^ 4 := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hge : ∫ p, φ₀ p * (512 * δ * s ^ 4) ≤ ∫ p, f p :=
      integral_mono ((hφ₀.continuous.integrable_of_hasCompactSupport hφ₀c).mul_const _) hfi
        fun p => mul_le_mul_of_nonneg_left (hcon p).le (hφ₀0 p)
    rw [integral_mul_const, hφ₀1, one_mul] at hge
    have : 0 < δ * s ^ 4 := by positivity
    linarith
  refine ⟨p, s, u, hs, hs1, hu, fun φ hφ hφc hφ0 M hM hsupp => ?_⟩
  have hM0 : 0 ≤ M := (hφ0 0).trans (hM 0)
  have hle : ∀ x, φ x ≤ (M • βp p) x := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ realHeisenbergMul p '' heisenbergBox s (s ^ 2)
    · obtain ⟨y, hy, rfl⟩ := hx
      show φ (realHeisenbergMul p y) ≤ M * β (realHeisenbergMul (-p) (realHeisenbergMul p y))
      rw [realHeisenbergMul_neg_left, hβdef, heisenbergBoxBump_eq_one hs hy, mul_one]
      exact hM _
    · rw [hsupp x hx]
      exact mul_nonneg hM0 (hβ0 _)
  calc columnDefect g κ u φ ≤ columnDefect g κ u (M • βp p) :=
        columnDefect_le_of_le hg hκ0 hκ hu hφ hφc ((hβp p).const_smul M)
          ((hβpc p).mono (Function.support_const_smul_subset _ _)) hle
    _ = M * columnDefect g κ u (βp p) :=
        columnDefect_smul κ u ((hβp p).differentiable (by simp)) M
    _ ≤ M * (512 * δ * s ^ 4) := mul_le_mul_of_nonneg_left hp hM0
    _ = ε * s ^ 4 * M := by rw [hδdef]; ring

end B0207

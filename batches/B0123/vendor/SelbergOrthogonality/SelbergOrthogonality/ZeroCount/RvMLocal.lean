module

public import SelbergOrthogonality.ZeroCount.RvMRight
public import SelbergOrthogonality.DensityUpper.ZeroDisc
public import PrimeNumberTheoremAnd.StrongPNT

@[expose] public section

noncomputable section

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace Selberg.ZeroCount

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

theorem finite_zeros_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0)
    {K : Set ℂ} (hK : IsCompact K) : (K ∩ {z | f z = 0}).Finite := by
  by_contra hinf
  have hinf' : (K ∩ {z | f z = 0}).Infinite := hinf
  obtain ⟨x, -, hacc⟩ := hinf'.exists_accPt_of_subset_isCompact hK inter_subset_left
  have han : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have hfeq : EqOn f 0 univ := by
    refine han.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ x) ?_
    simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
    exact hacc.mono (principal_mono.mpr fun _ h => h.2)
  exact hc (hfeq (mem_univ c))

def fc (g : ℂ → ℂ) (c z : ℂ) : ℂ := g (c + 4 * z) / g c

theorem hasDerivAt_affine (c z : ℂ) : HasDerivAt (fun z : ℂ => c + 4 * z) 4 z := by
  simpa using ((hasDerivAt_id z).const_mul (4 : ℂ)).const_add c

theorem fc_differentiable (hg : Differentiable ℂ g) (c : ℂ) : Differentiable ℂ (fc g c) :=
  fun z => ((hg (c + 4 * z)).comp z (hasDerivAt_affine c z).differentiableAt).div_const _

theorem fc_zero {c : ℂ} (hc : g c ≠ 0) : fc g c 0 = 1 := by
  simp [fc, hc]

theorem fc_eq_zero {c : ℂ} (hc : g c ≠ 0) (z : ℂ) : fc g c z = 0 ↔ g (c + 4 * z) = 0 := by
  simp [fc, hc]

theorem fc_order (hg : Differentiable ℂ g) {c : ℂ} (hc : g c ≠ 0) (z : ℂ) :
    analyticOrderNatAt (fc g c) z = analyticOrderNatAt g (c + 4 * z) := by
  have h1 : analyticOrderNatAt (fc g c) z = analyticOrderNatAt (fun z => g (c + 4 * z)) z :=
    analyticOrderNatAt_fun_div_const (f := fun z => g (c + 4 * z)) hc
      ((hg.comp fun w => (hasDerivAt_affine c w).differentiableAt).analyticAt z)
  rw [h1]
  unfold analyticOrderNatAt
  congr 1
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := g) (g := fun z : ℂ => c + 4 * z)
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) (by
      rw [(hasDerivAt_affine c z).deriv]
      norm_num)

theorem fc_logDeriv (hg : Differentiable ℂ g) {c : ℂ} (hc : g c ≠ 0) {z : ℂ}
    (hz : g (c + 4 * z) ≠ 0) :
    deriv (fc g c) z / fc g c z = 4 * logDeriv g (c + 4 * z) := by
  have hd : HasDerivAt (fc g c) (deriv g (c + 4 * z) * 4 / g c) z :=
    ((hg (c + 4 * z)).hasDerivAt.comp z (hasDerivAt_affine c z)).div_const (g c)
  rw [hd.deriv, logDeriv_apply]
  unfold fc
  field_simp

theorem fc_bound (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ D : ℝ, 0 < D ∧ ∀ τ : ℝ, 3 ≤ τ → ∃ B : ℝ, 1 < B ∧ Real.log B ≤ D * Real.log τ ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖fc g (2 + τ * I) z‖ ≤ B := by
  obtain ⟨K, hK, hlow⟩ := h.norm_lower he
  obtain ⟨C, hC, k, hup⟩ := h.regularized_polynomial_on_strip ha (-2) 6
  have hlC : 0 < Real.log (C + 2) := Real.log_pos (by linarith)
  refine ⟨Real.log (C + 2) + K + 3 * k + 1, by positivity, fun τ hτ => ?_⟩
  have hE : 1 ≤ Real.exp K := Real.one_le_exp hK
  have hP : 1 ≤ (5 + τ) ^ k := one_le_pow₀ (by linarith)
  refine ⟨(C + 2) * Real.exp K * (5 + τ) ^ k, ?_, ?_, ?_⟩
  · calc (1 : ℝ) < C + 2 := by linarith
      _ ≤ (C + 2) * Real.exp K := le_mul_of_one_le_right (by linarith) hE
      _ ≤ (C + 2) * Real.exp K * (5 + τ) ^ k := le_mul_of_one_le_right (by positivity) hP
  · have hlt : 1 ≤ Real.log τ := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    have h5 : Real.log (5 + τ) ≤ 2 * Real.log τ := by
      have h3 : Real.log (5 + τ) ≤ Real.log (3 * τ) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h3
      have : Real.log 3 ≤ Real.log τ := Real.log_le_log (by norm_num) hτ
      linarith
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  · intro z hz
    set c : ℂ := 2 + τ * I with hc
    have hcre : c.re = 2 := by simp [hc]
    have hcim : c.im = τ := by simp [hc]
    have hgc : Real.exp (-K) ≤ ‖g c‖ := hlow c (by rw [hcre])
    have hgc0 : 0 < ‖g c‖ := lt_of_lt_of_le (Real.exp_pos _) hgc
    have hre := Complex.abs_re_le_norm z
    have him := Complex.abs_im_le_norm z
    have hwre : (c + 4 * z).re = 2 + 4 * z.re := by simp [hcre]
    have hwim : (c + 4 * z).im = τ + 4 * z.im := by simp [hcim]
    have h1 : ‖g (c + 4 * z)‖ ≤ C * (1 + |(c + 4 * z).im|) ^ k :=
      hup _ (by rw [hwre]; linarith [(abs_le.mp hre).1]) (by rw [hwre]; linarith [(abs_le.mp hre).2])
    have h2 : 1 + |(c + 4 * z).im| ≤ 5 + τ := by
      rw [hwim]
      have := abs_add_le τ (4 * z.im)
      rw [abs_of_pos (by linarith : (0:ℝ) < τ), abs_mul] at this
      norm_num at this
      linarith
    unfold fc
    rw [norm_div, div_le_iff₀ hgc0]
    calc ‖g (c + 4 * z)‖ ≤ C * (5 + τ) ^ k := h1.trans (by gcongr)
      _ ≤ (C + 2) * Real.exp K * (5 + τ) ^ k * Real.exp (-K) := by
        rw [show (C + 2) * Real.exp K * (5 + τ) ^ k * Real.exp (-K) = (C + 2) * (5 + τ) ^ k by
          rw [Real.exp_neg]; field_simp]
        gcongr
        linarith
      _ ≤ (C + 2) * Real.exp K * (5 + τ) ^ k * ‖g c‖ := by gcongr

theorem fc_finite (h : Continuation a A m g) (he : GlobalEuler a) (τ : ℝ) :
    (SetOfZeros 1 (fc g (2 + τ * I))).Finite := by
  have hgc : g (2 + τ * I) ≠ 0 := h.ne_zero_right he (by simp)
  refine (finite_zeros_compact (fc_differentiable h.entire _) (c := 0)
    (by rw [fc_zero hgc]; exact one_ne_zero) (isCompact_closedBall 0 1)).subset ?_
  intro z hz
  exact ⟨by simpa using hz.1, hz.2⟩

theorem local_count (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ C : ℝ, ∀ τ : ℝ, 3 ≤ τ → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, g ρ = 0 ∧ ‖ρ - (2 + τ * I)‖ ≤ 5 / 2) →
        (∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ)) ≤ C * Real.log τ := by
  obtain ⟨D, hD, hB⟩ := fc_bound h ha he
  have hl : 0 < Real.log ((3 / 4) / (5 / 8) : ℝ) := Real.log_pos (by norm_num)
  refine ⟨D / Real.log ((3 / 4) / (5 / 8) : ℝ), fun τ hτ S hS => ?_⟩
  obtain ⟨B, hB1, hlogB, hfB⟩ := hB τ hτ
  set c : ℂ := 2 + τ * I with hc
  have hgc : g c ≠ 0 := h.ne_zero_right he (by simp [hc])
  have hgd := h.entire
  have hfd := fc_differentiable hgd c
  have hfin := fc_finite h he τ
  have hZ := ZerosBound (r := 5 / 8) (R := 3 / 4) (B := B) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun z _ => hfd.analyticAt z) (fc_zero hgc) hfin (fun z hz => hfB z (by linarith))
  set F := (finiteSetOfZeros_mono (r := 5 / 8) (by norm_num) hfin).toFinset with hF
  set φ : ℂ → ℂ := fun ρ => (ρ - c) / 4 with hφ
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have hinj : Set.InjOn φ S := fun x _ y _ hxy =>
    sub_left_inj.mp ((div_left_inj' h4).mp hxy)
  have hsub : S.image φ ⊆ F := by
    intro w hw
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
    rw [hF, Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩
    · simp only [hφ, norm_div]
      norm_num
      linarith [(hS ρ hρ).2]
    · rw [fc_eq_zero hgc]
      have e : c + 4 * φ ρ = ρ := by
        simp only [hφ]
        ring
      rw [e]
      exact (hS ρ hρ).1
  have hord : ∀ ρ, analyticOrderNatAt g ρ = analyticOrderNatAt (fc g c) (φ ρ) := by
    intro ρ
    rw [fc_order hgd hgc]
    congr 1
    simp only [hφ]
    ring
  calc (∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ))
      = ∑ w ∈ S.image φ, (analyticOrderNatAt (fc g c) w : ℝ) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun ρ _ => by rw [hord]
    _ ≤ ∑ w ∈ F, (analyticOrderNatAt (fc g c) w : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ 1 / Real.log ((3 / 4) / (5 / 8) : ℝ) * Real.log B := by
        exact_mod_cast hZ
    _ ≤ D / Real.log ((3 / 4) / (5 / 8) : ℝ) * Real.log τ := by
        rw [one_div_mul_eq_div, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hlogB hl.le

theorem im_inv_integral {a b : ℝ} (hab : a ≤ b) (w : ℂ) (hw : ∀ x ∈ Icc a b, (x : ℂ) - w ≠ 0) :
    |(∫ x in a..b, ((x : ℂ) - w)⁻¹).im| ≤ Real.pi := by
  have hcont : ContinuousOn (fun x : ℝ => ((x : ℂ) - w)⁻¹) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ContinuousOn.inv₀ (by fun_prop) hw
  have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume)
  have him := intervalIntegral.intervalIntegral_im hint
  simp only [RCLike.im_to_complex] at him
  rw [← him]
  have hval : ∀ x : ℝ, (((x : ℂ) - w)⁻¹).im = w.im / ((x - w.re) ^ 2 + w.im ^ 2) := by
    intro x
    simp only [Complex.inv_im, Complex.normSq_apply, Complex.sub_im,
      Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re]
    ring
  simp_rw [hval]
  by_cases hv : w.im = 0
  · simp [hv, Real.pi_pos.le]
  · have hsq : 0 < w.im ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hv))
    have hderiv : ∀ x ∈ uIcc a b, HasDerivAt (fun x => Real.arctan ((x - w.re) / w.im))
        (w.im / ((x - w.re) ^ 2 + w.im ^ 2)) x := by
      intro x _
      have h1 : HasDerivAt (fun x : ℝ => (x - w.re) / w.im) (1 / w.im) x := by
        simpa using ((hasDerivAt_id x).sub_const w.re).div_const w.im
      convert h1.arctan using 1
      have hp : 0 < (x - w.re) ^ 2 + w.im ^ 2 := by positivity
      field_simp
      ring
    have hcont2 : ContinuousOn (fun x : ℝ => w.im / ((x - w.re) ^ 2 + w.im ^ 2)) (uIcc a b) :=
      ContinuousOn.div continuousOn_const (by fun_prop) fun x _ => by positivity
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont2.intervalIntegrable]
    have := Real.arctan_lt_pi_div_two ((b - w.re) / w.im)
    have := Real.neg_pi_div_two_lt_arctan ((b - w.re) / w.im)
    have := Real.arctan_lt_pi_div_two ((a - w.re) / w.im)
    have := Real.neg_pi_div_two_lt_arctan ((a - w.re) / w.im)
    rw [abs_le]
    constructor <;> linarith

theorem continuous_deriv_of_diff {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Continuous (deriv f) :=
  continuous_iff_continuousAt.mpr fun z => (hf.analyticAt z).deriv.continuousAt

theorem horiz_im (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ C : ℝ, ∀ τ : ℝ, 3 ≤ τ → (∀ x : ℝ, x ∈ Icc (1 / 2 : ℝ) 2 → g (x + τ * I) ≠ 0) →
      |(∫ x in (1 / 2 : ℝ)..2, logDeriv g (x + τ * I)).im| ≤ C * Real.log τ := by
  obtain ⟨D, hD, hB⟩ := fc_bound h ha he
  set M : ℝ := 16 * (1 / 2) ^ 2 / (1 / 2 - 3 / 8) ^ 3 +
    1 / (((3 / 4) ^ 2 / (5 / 8) - 5 / 8) * Real.log ((3 / 4) / (5 / 8))) with hM
  have hl1 : 0 < Real.log ((3 / 4) / (1 / 2) : ℝ) := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log ((3 / 4) / (5 / 8) : ℝ) := Real.log_pos (by norm_num)
  have hMpos : 0 < M := by
    simp only [hM]
    have : (0 : ℝ) < ((3 / 4) ^ 2 / (5 / 8) - 5 / 8) := by norm_num
    positivity
  refine ⟨(Real.pi / Real.log ((3 / 4) / (1 / 2) : ℝ) + 3 / 8 * M) * D, fun τ hτ hz => ?_⟩
  obtain ⟨B, hB1, hlogB, hfB⟩ := hB τ hτ
  have hlB : 0 < Real.log B := Real.log_pos hB1
  set c : ℂ := 2 + τ * I with hc
  have hgc : g c ≠ 0 := h.ne_zero_right he (by simp [hc])
  have hgd := h.entire
  have hfd := fc_differentiable hgd c
  have hfin := fc_finite h he τ
  have hZ := ZerosBound (r := 1 / 2) (R := 3 / 4) (B := B) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun z _ => hfd.analyticAt z) (fc_zero hgc) hfin (fun z hz => hfB z (by linarith))
  set F := (finiteSetOfZeros_mono (r := 1 / 2) (by norm_num) hfin).toFinset with hF
  have hFz : ∀ ρ ∈ F, g (c + 4 * ρ) = 0 := by
    intro ρ hρ
    rw [hF, Set.Finite.mem_toFinset] at hρ
    exact (fc_eq_zero hgc ρ).mp hρ.2
  have hpt : ∀ x : ℝ, c + 4 * (((x : ℂ) - 2) / 4) = x + τ * I := by
    intro x
    simp only [hc]
    ring
  have hne : ∀ x ∈ Icc (1 / 2 : ℝ) 2, ∀ ρ ∈ F, (x : ℂ) - (2 + 4 * ρ) ≠ 0 := by
    intro x hx ρ hρ h0
    apply hz x hx
    have e : (x : ℂ) + τ * I = c + 4 * ρ := by
      simp only [hc]
      linear_combination h0
    rw [e]
    exact hFz ρ hρ
  set L : ℝ → ℂ := fun x => logDeriv g (x + τ * I) with hL
  set S : ℝ → ℂ := fun x => ∑ ρ ∈ F, (analyticOrderNatAt (fc g c) ρ : ℂ) * ((x : ℂ) - (2 + 4 * ρ))⁻¹
    with hS
  have herr : ∀ x ∈ Icc (1 / 2 : ℝ) 2, ‖L x - S x‖ ≤ M * Real.log B / 4 := by
    intro x hx
    set z : ℂ := ((x : ℂ) - 2) / 4 with hzdef
    have hzn : ‖z‖ ≤ 3 / 8 := by
      have e : z = (((x - 2) / 4 : ℝ) : ℂ) := by
        simp only [hzdef]
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    have hgz : g (c + 4 * z) ≠ 0 := by
      rw [hpt]
      exact hz x hx
    have hmem : z ∈ closedBall (0 : ℂ) (3 / 8) \ SetOfZeros (5 / 8) (fc g c) := by
      refine ⟨by simpa using hzn, fun hs => ?_⟩
      exact hgz ((fc_eq_zero hgc z).mp hs.2)
    have hFB := FinalBound (r' := 3 / 8) (r := 1 / 2) (R' := 5 / 8) (R := 3 / 4) hB1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun z _ => hfd.analyticAt z) (fc_zero hgc) hfin (fun z hz => hfB z (by linarith)) hmem
    rw [← hM] at hFB
    rw [fc_logDeriv hgd hgc hgz, hpt] at hFB
    have hsum : ∑ ρ ∈ F, (analyticOrderNatAt (fc g c) ρ : ℂ) / (z - ρ) = 4 * S x := by
      simp only [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have h1 := hne x hx ρ hρ
      have e : (((x : ℂ) - 2) / 4 - ρ) = ((x : ℂ) - (2 + 4 * ρ)) / 4 := by ring
      simp only [hzdef]
      rw [e]
      field_simp
    rw [hsum, ← mul_sub, norm_mul] at hFB
    norm_num at hFB
    show ‖L x - S x‖ ≤ M * Real.log B / 4
    simp only [hL]
    linarith
  have hLc : ContinuousOn L (Icc (1 / 2 : ℝ) 2) := by
    simp only [hL, logDeriv_apply]
    exact ContinuousOn.div ((continuous_deriv_of_diff hgd).comp_continuousOn (by fun_prop))
      (hgd.continuous.comp_continuousOn (by fun_prop)) hz
  have hSc : ContinuousOn S (Icc (1 / 2 : ℝ) 2) := by
    simp only [hS]
    refine continuousOn_finsetSum _ fun ρ hρ => ?_
    exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => hne x hx ρ hρ)
  have huIcc : uIcc (1 / 2 : ℝ) 2 = Icc (1 / 2) 2 := uIcc_of_le (by norm_num)
  have hSi : IntervalIntegrable S MeasureTheory.volume (1 / 2 : ℝ) 2 :=
    (huIcc ▸ hSc).intervalIntegrable
  have hEi : IntervalIntegrable (fun x => L x - S x) MeasureTheory.volume (1 / 2 : ℝ) 2 :=
    (huIcc ▸ (hLc.sub hSc)).intervalIntegrable
  have hsplit : (∫ x in (1 / 2 : ℝ)..2, L x) =
      (∫ x in (1 / 2 : ℝ)..2, S x) + ∫ x in (1 / 2 : ℝ)..2, (L x - S x) := by
    rw [← intervalIntegral.integral_add hSi hEi]
    congr 1
    ext x
    ring
  have hSint : (∫ x in (1 / 2 : ℝ)..2, S x) =
      ∑ ρ ∈ F, (analyticOrderNatAt (fc g c) ρ : ℂ) * ∫ x in (1 / 2 : ℝ)..2, ((x : ℂ) - (2 + 4 * ρ))⁻¹ := by
    simp only [hS]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun ρ _ => intervalIntegral.integral_const_mul _ _
    · intro ρ hρ
      refine ContinuousOn.intervalIntegrable ?_
      rw [huIcc]
      exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) fun x hx => hne x hx ρ hρ)
  have hSim : |(∫ x in (1 / 2 : ℝ)..2, S x).im| ≤
      Real.pi * ∑ ρ ∈ F, (analyticOrderNatAt (fc g c) ρ : ℝ) := by
    rw [hSint, Complex.im_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
    have hb := im_inv_integral (a := 1 / 2) (b := 2) (by norm_num) (2 + 4 * ρ) (hne · · ρ hρ)
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero, abs_mul,
      Nat.abs_cast]
    nlinarith [Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt (fc g c) ρ)]
  have hEim : |(∫ x in (1 / 2 : ℝ)..2, (L x - S x)).im| ≤ M * Real.log B / 4 * (3 / 2) := by
    refine (Complex.abs_im_le_norm _).trans ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := 2)
      (f := fun x => L x - S x) (C := M * Real.log B / 4) (fun x hx => herr x
        ⟨le_of_lt (by rw [uIoc_of_le (by norm_num)] at hx; exact hx.1),
         by rw [uIoc_of_le (by norm_num)] at hx; exact hx.2⟩)
    norm_num at this ⊢
    linarith
  have hZ' : ∑ ρ ∈ F, (analyticOrderNatAt (fc g c) ρ : ℝ) ≤
      1 / Real.log ((3 / 4) / (1 / 2) : ℝ) * Real.log B := by
    exact_mod_cast hZ
  show |(∫ x in (1 / 2 : ℝ)..2, L x).im| ≤ _
  rw [hsplit, Complex.add_im]
  calc |(∫ x in (1 / 2 : ℝ)..2, S x).im + (∫ x in (1 / 2 : ℝ)..2, (L x - S x)).im|
      ≤ |(∫ x in (1 / 2 : ℝ)..2, S x).im| + |(∫ x in (1 / 2 : ℝ)..2, (L x - S x)).im| :=
        abs_add_le _ _
    _ ≤ Real.pi * (1 / Real.log ((3 / 4) / (1 / 2) : ℝ) * Real.log B) + M * Real.log B / 4 * (3 / 2) := by
        gcongr
        exact hSim.trans (by gcongr)
    _ = (Real.pi / Real.log ((3 / 4) / (1 / 2) : ℝ) + 3 / 8 * M) * Real.log B := by ring
    _ ≤ (Real.pi / Real.log ((3 / 4) / (1 / 2) : ℝ) + 3 / 8 * M) * (D * Real.log τ) := by
        gcongr
    _ = (Real.pi / Real.log ((3 / 4) / (1 / 2) : ℝ) + 3 / 8 * M) * D * Real.log τ := by ring

end Selberg.ZeroCount

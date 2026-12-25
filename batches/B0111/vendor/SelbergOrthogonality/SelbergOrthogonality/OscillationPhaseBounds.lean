module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace Selberg

def phaseUnit (p : ℝ) : ℂ := Complex.exp ((p : ℂ) * Complex.I)

@[simp] private theorem norm_phaseUnit (p : ℝ) : ‖phaseUnit p‖ = 1 := by
  simp [phaseUnit, Complex.norm_exp, Complex.mul_re]

private theorem phaseUnit_deriv {p p' : ℝ → ℝ} {x : ℝ}
    (hp : HasDerivAt p (p' x) x) :
    HasDerivAt (fun y => phaseUnit (p y)) ((p' x : ℂ) * Complex.I * phaseUnit (p x)) x := by
  have h := (hp.ofReal_comp.mul_const Complex.I).cexp
  simpa only [phaseUnit, mul_comm (Complex.exp _)] using h

private theorem Icc_left_subset {a s b : ℝ} (hs : s ≤ b) : Icc a s ⊆ Icc a b :=
  fun _ hx => ⟨hx.1, hx.2.trans hs⟩

private theorem Icc_right_subset {a s b : ℝ} (hs : a ≤ s) : Icc s b ⊆ Icc a b :=
  fun _ hx => ⟨hs.trans hx.1, hx.2⟩

theorem oscillatory_first_derivative {a b M ε : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hε : 0 < ε)
    {A A' p p' p'' : ℝ → ℝ}
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (A' x) x) (hA' : ContinuousOn A' (Icc a b))
    (hAb : ∀ x ∈ Icc a b, |A x| ≤ M)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ∀ x ∈ Icc a b, HasDerivAt p' (p'' x) x)
    (hp'' : ContinuousOn p'' (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, 0 ≤ p'' x)
    (hspeed : ∀ x ∈ Icc a b, ε ≤ |p' x|) :
    ‖∫ x in a..b, (A x : ℂ) * phaseUnit (p x)‖ ≤
      (4 * M + ∫ x in a..b, |A' x|) / ε := by
  let B (x : ℝ) := A x / p' x
  let q (x : ℝ) := p'' x / (p' x)^2
  let B' (x : ℝ) := A' x / p' x - A x * q x
  have hpn (x : ℝ) (hx : x ∈ Icc a b) : p' x ≠ 0 :=
    abs_pos.mp (hε.trans_le (hspeed x hx))
  have hpc : ContinuousOn p' (Icc a b) := fun x hx => (hp' x hx).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Icc a b) := fun x hx => (hA x hx).continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (Icc a b) := hp''.div (hpc.pow 2) fun x hx => pow_ne_zero _ (hpn x hx)
  have hqn (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ q x :=
    div_nonneg (hcurv x hx) (sq_nonneg _)
  have hBc : ContinuousOn B' (Icc a b) :=
    (hA'.div hpc hpn).sub (hAc.mul hqc)
  have hB (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt B (B' x) x := by
    convert (hA x hx).div (hp' x hx) (hpn x hx) using 1
    dsimp [B', q]
    field_simp
  have hV (x : ℝ) (hx : x ∈ Icc a b) := phaseUnit_deriv (hp x hx)
  let V (x : ℝ) := phaseUnit (p x)
  let V' (x : ℝ) := (p' x : ℂ) * Complex.I * V x
  have hVc : ContinuousOn V (Icc a b) := fun x hx => (hV x hx).continuousAt.continuousWithinAt
  have hV'c : ContinuousOn V' (Icc a b) := (Complex.continuous_ofReal.comp_continuousOn hpc).mul
    (continuousOn_const (c := Complex.I)) |>.mul hVc
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun x => (B x : ℂ)) (u' := fun x => (B' x : ℂ)) (v := V) (v' := V')
    (fun x hx => (hB x (uIcc_of_le hab ▸ hx)).ofReal_comp)
    (fun x hx => hV x (uIcc_of_le hab ▸ hx))
    ((uIcc_of_le hab ▸ Complex.continuous_ofReal.comp_continuousOn hBc).intervalIntegrable)
    ((uIcc_of_le hab ▸ hV'c).intervalIntegrable)
  have he (x : ℝ) (hx : x ∈ Icc a b) :
      (B x : ℂ) * V' x = Complex.I * ((A x : ℂ) * V x) := by
    unfold B V'
    rw [Complex.ofReal_div]
    have hn : (p' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpn x hx)
    field_simp
  have he' : (∫ x in a..b, (B x : ℂ) * V' x) =
      Complex.I * ∫ x in a..b, (A x : ℂ) * V x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun x hx => he x (uIcc_of_le hab ▸ hx))
  rw [he'] at hparts
  have habs (x : ℝ) (hx : x ∈ Icc a b) : ‖(B x : ℂ) * V x‖ ≤ M / ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖V x‖ = 1 from norm_phaseUnit _,
      mul_one]
    unfold B
    rw [abs_div]
    exact div_le_div₀ hM (hAb x hx) hε (hspeed x hx)
  have hqint : (∫ x in a..b, q x) ≤ 2 / ε := by
    have hinv (x : ℝ) (hx : x ∈ Icc a b) :
        HasDerivAt (fun y => -(p' y)⁻¹) (q x) x := by
      convert ((hp' x hx).inv (hpn x hx)).neg using 1
      dsimp [q]
      ring
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hinv x (uIcc_of_le hab ▸ hx)) (uIcc_of_le hab ▸ hqc).intervalIntegrable
    have hb₁ (x : ℝ) (hx : x ∈ Icc a b) : |(p' x)⁻¹| ≤ ε⁻¹ := by
      rw [abs_inv]
      exact inv_anti₀ hε (hspeed x hx)
    rw [hh, neg_sub_neg, div_eq_mul_inv]
    linarith [hb₁ a (left_mem_Icc.mpr hab), hb₁ b (right_mem_Icc.mpr hab),
      le_abs_self ((p' a)⁻¹), neg_abs_le ((p' b)⁻¹)]
  have herror : ‖∫ x in a..b, (B' x : ℂ) * V x‖ ≤
      ((∫ x in a..b, |A' x|) / ε) + M * (2 / ε) := by
    have hleft : ContinuousOn (fun x => ‖(B' x : ℂ) * V x‖) (Icc a b) :=
      ((Complex.continuous_ofReal.comp_continuousOn hBc).mul hVc).norm
    have hright : ContinuousOn (fun x => |A' x| / ε + M * q x) (Icc a b) :=
      (hA'.abs.div_const _).add (hqc.const_mul _)
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    calc
      _ ≤ ∫ x in a..b, |A' x| / ε + M * q x := by
        apply intervalIntegral.integral_mono_on hab
          (uIcc_of_le hab ▸ hleft).intervalIntegrable (uIcc_of_le hab ▸ hright).intervalIntegrable
        intro x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖V x‖ = 1 from norm_phaseUnit _, mul_one]
        unfold B'
        refine (abs_sub _ _).trans ?_
        rw [abs_div, abs_mul, abs_of_nonneg (hqn x hx)]
        exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hε (hspeed x hx))
          (mul_le_mul_of_nonneg_right (hAb x hx) (hqn x hx))
      _ ≤ _ := by
        rw [intervalIntegral.integral_add (uIcc_of_le hab ▸ hA'.abs.div_const _).intervalIntegrable
          (uIcc_of_le hab ▸ hqc.const_mul _).intervalIntegrable, intervalIntegral.integral_div,
          intervalIntegral.integral_const_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hqint hM) _
  have hn := congrArg norm hparts
  rw [norm_mul, Complex.norm_I, one_mul] at hn
  change ‖∫ x in a..b, (A x : ℂ) * V x‖ ≤ _
  rw [hn]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  have h₁ := habs a (left_mem_Icc.mpr hab)
  have h₂ := habs b (right_mem_Icc.mpr hab)
  simp only [div_eq_mul_inv] at h₁ h₂ herror ⊢
  linarith [herror]

private theorem split_monotone_threshold {a b v : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    ∃ s ∈ Icc a b, (a < s → ∀ x ∈ Icc a s, f x ≤ v) ∧
      (s < b → ∀ x ∈ Icc s b, v ≤ f x) := by
  by_cases ha : v ≤ f a
  · exact ⟨a, left_mem_Icc.mpr hab, fun h => (lt_irrefl _ h).elim,
      fun _ _ hx => ha.trans (hm (left_mem_Icc.mpr hab) hx hx.1)⟩
  by_cases hb : f b ≤ v
  · exact ⟨b, right_mem_Icc.mpr hab, fun _ _ hx => (hm hx (right_mem_Icc.mpr hab) hx.2).trans hb,
      fun h => (lt_irrefl _ h).elim⟩
  obtain ⟨s, hs, hv⟩ := intermediate_value_Icc hab hc ⟨le_of_not_ge ha, le_of_not_ge hb⟩
  exact ⟨s, hs, fun _ _ hx => hv ▸ hm (Icc_left_subset hs.2 hx) hs hx.2,
    fun _ _ hx => hv ▸ hm hs (Icc_right_subset hs.1 hx) hx.1⟩

theorem oscillatory_second_derivative {a b M Λ : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hΛ : 0 < Λ)
    {A A' p p' p'' : ℝ → ℝ}
    (hA : ∀ x ∈ Icc a b, HasDerivAt A (A' x) x) (hA' : ContinuousOn A' (Icc a b))
    (hAb : ∀ x ∈ Icc a b, |A x| ≤ M)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p' x) x)
    (hp' : ∀ x ∈ Icc a b, HasDerivAt p' (p'' x) x)
    (hp'' : ContinuousOn p'' (Icc a b))
    (hcurv : ∀ x ∈ Icc a b, Λ ≤ p'' x) :
    ‖∫ x in a..b, (A x : ℂ) * phaseUnit (p x)‖ ≤
      (10 * M + 2 * ∫ x in a..b, |A' x|) / Real.sqrt Λ := by
  let ε := Real.sqrt Λ
  have hε : 0 < ε := Real.sqrt_pos_of_pos hΛ
  have hεsq : ε ^ 2 = Λ := Real.sq_sqrt hΛ.le
  have hpc : ContinuousOn p' (Icc a b) := fun x hx => (hp' x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn p' (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hpc
    · intro x hx
      exact (hp' x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hp' x (interior_subset hx)).deriv]
      exact hΛ.le.trans (hcurv x (interior_subset hx))
  obtain ⟨s, hs, hsleft, hsright⟩ := split_monotone_threshold (v := -ε) hab hpc hmono
  have hsb := Icc_right_subset (b := b) hs.1
  obtain ⟨t, ht, htleft, htright⟩ :=
    split_monotone_threshold (v := ε) hs.2 (hpc.mono hsb) (hmono.mono hsb)
  have hast := Icc_left_subset (a := a) hs.2
  have hst := (Icc_left_subset (a := s) ht.2).trans hsb
  have htb := Icc_right_subset (b := b) (hs.1.trans ht.1)
  have hwidth : t - s ≤ 2 * ε / Λ := by
    rcases ht.1.eq_or_lt with h | h
    · rw [h, sub_self]
      positivity
    have ht' := (hpc.mono hst)
    obtain ⟨c, hc, hcm⟩ := exists_deriv_eq_slope p' h ht'
      (fun x hx => (hp' x (hst ⟨hx.1.le, hx.2.le⟩)).differentiableAt.differentiableWithinAt)
    rw [(hp' c (hst ⟨hc.1.le, hc.2.le⟩)).deriv] at hcm
    have hu := hcurv c (hst ⟨hc.1.le, hc.2.le⟩)
    rw [hcm] at hu
    have hpd := (le_div_iff₀ (sub_pos.mpr h)).mp hu
    have hlo := hsright (h.trans_le ht.2) s (left_mem_Icc.mpr hs.2)
    have hhi := htleft h t (right_mem_Icc.mpr ht.1)
    apply (le_div_iff₀ hΛ).mpr
    linarith
  let f := fun x => (A x : ℂ) * phaseUnit (p x)
  let TV : ℝ := ∫ x in a..b, |A' x|
  have hfc : ContinuousOn f (Icc a b) := by
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.comp_continuousOn
        (fun x hx => (hA x hx).continuousAt.continuousWithinAt)
    · exact fun x hx => (phaseUnit_deriv (hp x hx)).continuousAt.continuousWithinAt
  have hTV : 0 ≤ TV := intervalIntegral.integral_nonneg_of_forall hab (fun _ => abs_nonneg _)
  have hTV' {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) (hlr : l ≤ r) :
      (∫ x in l..r, |A' x|) ≤ TV :=
    intervalIntegral.integral_mono_interval hl hlr hr (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (uIcc_of_le hab ▸ hA'.abs).intervalIntegrable
  have houter {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) (hlr : l ≤ r)
      (hfast : l < r → ∀ x ∈ Icc l r, ε ≤ |p' x|) :
      ‖∫ x in l..r, f x‖ ≤ (4 * M + TV) / ε := by
    rcases hlr.eq_or_lt with rfl | hh
    · simp only [intervalIntegral.integral_same, norm_zero]
      positivity
    have hsub : Icc l r ⊆ Icc a b := fun _ hx => ⟨hl.trans hx.1, hx.2.trans hr⟩
    exact (oscillatory_first_derivative hlr hM hε (fun x hx => hA x (hsub hx)) (hA'.mono hsub)
      (fun x hx => hAb x (hsub hx)) (fun x hx => hp x (hsub hx)) (fun x hx => hp' x (hsub hx))
      (hp''.mono hsub) (fun x hx => hΛ.le.trans (hcurv x (hsub hx))) (hfast hh)).trans
        (div_le_div_of_nonneg_right (add_le_add_right (hTV' hl hr hlr) _) hε.le)
  have hslow : ‖∫ x in s..t, f x‖ ≤ M * (2 * ε / Λ) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) ?_).trans ?_
    · intro x hx
      rw [uIoc_of_le ht.1] at hx
      have hh := hAb x (hst ⟨hx.1.le, hx.2⟩)
      simpa [f, norm_mul, Complex.norm_real, Real.norm_eq_abs] using hh
    · rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      exact mul_le_mul_of_nonneg_left hwidth hM
  have hleft := houter le_rfl hs.2 hs.1 fun hp x hx =>
    le_trans (by linarith [hsleft hp x hx] : ε ≤ -(p' x)) (neg_le_abs _)
  have hright := houter (hs.1.trans ht.1) le_rfl ht.2 fun hp x hx =>
    (htright hp x hx).trans (le_abs_self _)
  have hi {l r : ℝ} (hlr : l ≤ r) (hsub : Icc l r ⊆ Icc a b) :
      IntervalIntegrable f volume l r := (uIcc_of_le hlr ▸ hfc.mono hsub).intervalIntegrable
  change ‖∫ x in a..b, f x‖ ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi hs.1 hast)
    ((hi ht.1 hst).trans (hi ht.2 htb)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi ht.1 hst) (hi ht.2 htb)]
  refine (norm_add_le _ _).trans ((add_le_add hleft ((norm_add_le _ _).trans
    (add_le_add hslow hright))).trans_eq ?_)
  change _ = _ / ε
  rw [← hεsq]
  field_simp
  ring

end Selberg

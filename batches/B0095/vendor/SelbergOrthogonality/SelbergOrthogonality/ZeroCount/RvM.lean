module

public import SelbergOrthogonality.ZeroCount.RvMLocal
public import SelbergOrthogonality.ZeroCount.RvMGamma
public import SelbergOrthogonality.ZeroCount.RvMArg

@[expose] public section

noncomputable section

open Complex Filter Topology Set Metric
open scoped ComplexConjugate
open Selberg.Explicit

namespace Selberg

def zerosIn (g : ℂ → ℂ) (t₀ U : ℝ) : ℝ :=
  ∑ᶠ (ρ : ℂ) (_ : g ρ = 0 ∧ t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U), (analyticOrderNatAt g ρ : ℝ)

namespace ZeroCount

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

theorem interval_conj (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, conj (f x) = conj (∫ x in a..b, f x) := by
  simp only [intervalIntegral, integral_conj, map_sub]

theorem zero_strip (hC : Continuation a A m g) (hE : GlobalEuler a) {s : ℂ}
    (hs : htop A < s.im) (hg : g s = 0) : 0 ≤ s.re ∧ s.re ≤ 1 :=
  xi_zero_re hC hE ((xi_zero_iff_im hC hs).mpr hg)

theorem refl_point (x y : ℝ) : 1 - conj ((x : ℂ) + y * I) = ((1 - x : ℝ) : ℂ) + y * I := by
  apply Complex.ext <;> simp

theorem logDeriv_cont {f : ℂ → ℂ} (hf : Differentiable ℂ f) {p : ℝ → ℂ} (hp : Continuous p)
    (hne : ∀ t, f (p t) ≠ 0) : Continuous fun t => logDeriv f (p t) := by
  simp only [logDeriv_apply]
  exact ((continuous_deriv_of_diff hf).comp hp).div (hf.continuous.comp hp) hne

theorem xi_line_ne (hC : Continuation a A m g) {τ : ℝ} (hτ : htop A < τ)
    (hg : ∀ x : ℝ, g (x + τ * I) ≠ 0) (x : ℝ) : xi A m g (x + τ * I) ≠ 0 := by
  rw [Ne, xi_zero_iff_im hC (by simpa using hτ)]
  exact hg x

theorem horiz_fold (hC : Continuation a A m g) {τ : ℝ} (hτ : htop A < τ)
    (hg : ∀ x : ℝ, g (x + τ * I) ≠ 0) :
    (∫ x in (-1 : ℝ)..2, logDeriv (xi A m g) (x + τ * I)).im =
      2 * (∫ x in (1 / 2 : ℝ)..2, logDeriv (xi A m g) (x + τ * I)).im := by
  set Φ : ℝ → ℂ := fun x => logDeriv (xi A m g) (x + τ * I) with hΦ
  have hc : Continuous Φ :=
    logDeriv_cont (xi_differentiable hC) (by fun_prop) (xi_line_ne hC hτ hg)
  have hsym : ∀ x : ℝ, Φ x = -conj (Φ (1 - x)) := by
    intro x
    simp only [hΦ]
    rw [logDeriv_xi_symm hC, refl_point]
  have hleft : ∫ x in (-1 : ℝ)..(1 / 2), Φ x = -conj (∫ x in (1 / 2 : ℝ)..2, Φ x) := by
    rw [intervalIntegral.integral_congr (g := fun x => -conj (Φ (1 - x))) (fun x _ => hsym x),
      intervalIntegral.integral_neg, interval_conj (fun x => Φ (1 - x)),
      intervalIntegral.integral_comp_sub_left Φ 1]
    norm_num
  have hsplit : ∫ x in (-1 : ℝ)..2, Φ x =
      (∫ x in (-1 : ℝ)..(1 / 2), Φ x) + ∫ x in (1 / 2 : ℝ)..2, Φ x :=
    (intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)).symm
  rw [hsplit, hleft]
  simp only [Complex.add_im, Complex.neg_im, Complex.conj_im, neg_neg]
  ring

theorem vert_fold (hC : Continuation a A m g) (τ₁ τ₂ : ℝ) :
    (VIntegral (logDeriv (xi A m g)) 2 τ₁ τ₂ - VIntegral (logDeriv (xi A m g)) (-1) τ₁ τ₂).im =
      2 * (∫ y in τ₁..τ₂, logDeriv (xi A m g) (((2 : ℝ) : ℂ) + y * I)).re := by
  have hsym : ∀ y : ℝ, logDeriv (xi A m g) (((-1 : ℝ) : ℂ) + y * I) =
      -conj (logDeriv (xi A m g) (((2 : ℝ) : ℂ) + y * I)) := by
    intro y
    rw [logDeriv_xi_symm hC, refl_point]
    norm_num
  unfold VIntegral
  rw [intervalIntegral.integral_congr (fun y _ => hsym y), intervalIntegral.integral_neg,
    interval_conj]
  simp only [smul_eq_mul, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

theorem rect_count (hC : Continuation a A m g) (hE : GlobalEuler a) {τ₁ τ₂ : ℝ} (h12 : τ₁ ≤ τ₂)
    (hτ : htop A < τ₁) (hg₁ : ∀ x : ℝ, g (x + τ₁ * I) ≠ 0) (hg₂ : ∀ x : ℝ, g (x + τ₂ * I) ≠ 0) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ g ρ = 0 ∧ τ₁ ≤ ρ.im ∧ ρ.im ≤ τ₂) ∧
      Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) =
        (∫ x in (1 / 2 : ℝ)..2, logDeriv (xi A m g) (x + τ₁ * I)).im -
        (∫ x in (1 / 2 : ℝ)..2, logDeriv (xi A m g) (x + τ₂ * I)).im +
        (∫ y in τ₁..τ₂, logDeriv (xi A m g) (((2 : ℝ) : ℂ) + y * I)).re := by
  have hτ₂ : htop A < τ₂ := by linarith
  set z : ℂ := -1 + τ₁ * I with hz
  set w : ℂ := 2 + τ₂ * I with hw
  have hzre : z.re = -1 := by simp [hz]
  have hzim : z.im = τ₁ := by simp [hz]
  have hwre : w.re = 2 := by simp [hw]
  have hwim : w.im = τ₂ := by simp [hw]
  have hd := xi_differentiable hC
  have hfin : (Rectangle z w ∩ {s | xi A m g s = 0}).Finite :=
    finite_zeros_compact hd (c := 2) (xi_ne_zero_of_one_lt hC hE (by norm_num))
      (IsCompact.reProdIm isCompact_uIcc isCompact_uIcc)
  have hb : ∀ s ∈ RectangleBorder z w, xi A m g s ≠ 0 := by
    intro s hs
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, hzre, hzim, hwre,
      hwim] at hs
    rcases hs with ((⟨-, h1⟩ | ⟨h1, -⟩) | ⟨-, h1⟩) | ⟨h1, -⟩
    · rw [Ne, xi_zero_iff_im hC (by rw [h1]; exact hτ)]
      have := hg₁ s.re
      rwa [← h1, Complex.re_add_im] at this
    · exact xi_ne_zero_of_neg hC hE (by rw [h1]; norm_num)
    · rw [Ne, xi_zero_iff_im hC (by rw [h1]; exact hτ₂)]
      have := hg₂ s.re
      rwa [← h1, Complex.re_add_im] at this
    · exact xi_ne_zero_of_one_lt hC hE (by rw [h1]; norm_num)
  have hR := rect_arg (f := xi A m g) (z := z) (w := w) (by rw [hzre, hwre]; norm_num)
    (by rw [hzim, hwim]; exact h12) (fun s _ => hd.analyticAt s)
    (fun s _ => xi_order_ne_top hC hE s) hb hfin
  set Z := hfin.toFinset with hZ
  have hmem : ∀ ρ, ρ ∈ Z ↔ g ρ = 0 ∧ τ₁ ≤ ρ.im ∧ ρ.im ≤ τ₂ := by
    intro ρ
    rw [hZ, Set.Finite.mem_toFinset]
    simp only [mem_inter_iff, Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le h12, uIcc_of_le (show (-1 : ℝ) ≤ 2 by norm_num), mem_Icc]
    constructor
    · rintro ⟨⟨-, hi1, hi2⟩, h0⟩
      exact ⟨(xi_zero_iff_im hC (by linarith)).mp h0, hi1, hi2⟩
    · rintro ⟨h0, h1, h2⟩
      have hs := zero_strip hC hE (by linarith) h0
      exact ⟨⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, h1, h2⟩,
        (xi_zero_iff_im hC (by linarith)).mpr h0⟩
  refine ⟨Z, hmem, ?_⟩
  have hord : ∑ ρ ∈ Z, (analyticOrderNatAt (xi A m g) ρ : ℂ) =
      ((∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [orderNat_xi_im hC (by linarith [((hmem ρ).mp hρ).2.1])]
  rw [hord] at hR
  set N : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) with hN
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hRI : RectangleIntegral (logDeriv (xi A m g)) z w = 2 * Real.pi * I * N := by
    rw [← hR]
    simp only [RectangleIntegral', smul_eq_mul]
    field_simp
  have him := congrArg Complex.im hRI
  have e : RectangleIntegral (logDeriv (xi A m g)) z w =
      (HIntegral (logDeriv (xi A m g)) (-1) 2 τ₁ - HIntegral (logDeriv (xi A m g)) (-1) 2 τ₂) +
      (VIntegral (logDeriv (xi A m g)) 2 τ₁ τ₂ - VIntegral (logDeriv (xi A m g)) (-1) τ₁ τ₂) := by
    unfold RectangleIntegral
    rw [hzre, hzim, hwre, hwim]
    ring
  rw [e, Complex.add_im, Complex.sub_im, vert_fold hC τ₁ τ₂] at him
  unfold HIntegral at him
  rw [horiz_fold hC hτ hg₁, horiz_fold hC hτ₂ hg₂] at him
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat] at him
  linarith

theorem horiz_xi (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ C : ℝ, ∀ τ : ℝ, 3 ≤ τ → htop A < τ → (∀ x : ℝ, g (x + τ * I) ≠ 0) →
      |(∫ x in (1 / 2 : ℝ)..2, logDeriv (xi A m g) (x + τ * I)).im| ≤ C * Real.log τ := by
  obtain ⟨C₁, hC₁⟩ := horiz_im h ha he
  obtain ⟨C₂, hC₂⟩ := norm_logDeriv_factor_le A
  refine ⟨C₁ + 3 / 2 * (m + C₂), fun τ hτ hτ' hg => ?_⟩
  have hlog : 1 ≤ Real.log τ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set Φ : ℝ → ℂ := fun x => logDeriv (xi A m g) (x + τ * I) with hΦ
  set Lg : ℝ → ℂ := fun x => logDeriv g (x + τ * I) with hLg
  have hΦc : Continuous Φ :=
    logDeriv_cont (xi_differentiable h) (by fun_prop) (xi_line_ne h hτ' hg)
  have hLc : Continuous Lg := logDeriv_cont h.entire (by fun_prop) hg
  have hpt : ∀ x ∈ Icc (1 / 2 : ℝ) 2, ‖Φ x - Lg x‖ ≤ (m + C₂) * Real.log τ := by
    intro x hx
    have hs : 0 < ((x : ℂ) + τ * I).re := by simp; linarith [hx.1]
    simp only [hΦ, hLg]
    rw [logDeriv_xi_eq h hs (hg x), add_sub_cancel_right]
    have hn : τ ≤ ‖(x : ℂ) + τ * I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + τ * I)
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at this
      rw [abs_of_pos (by linarith)] at this
      exact this
    have h1 : ‖(m : ℂ) / ((x : ℂ) + τ * I)‖ ≤ m := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (Nat.cast_nonneg m) (by linarith)
    have h2 := hC₂ x τ hx.1 hx.2 hτ
    calc ‖(m : ℂ) / ((x : ℂ) + τ * I) + logDeriv A.factor ((x : ℂ) + τ * I)‖
        ≤ ‖(m : ℂ) / ((x : ℂ) + τ * I)‖ + ‖logDeriv A.factor ((x : ℂ) + τ * I)‖ := norm_add_le _ _
      _ ≤ m * Real.log τ + C₂ * Real.log τ := by
        have : (m : ℝ) ≤ m * Real.log τ := le_mul_of_one_le_right (Nat.cast_nonneg m) hlog
        linarith
      _ = (m + C₂) * Real.log τ := by ring
  have hsplit : (∫ x in (1 / 2 : ℝ)..2, Φ x) =
      (∫ x in (1 / 2 : ℝ)..2, Lg x) + ∫ x in (1 / 2 : ℝ)..2, (Φ x - Lg x) := by
    have hEi : IntervalIntegrable (fun x => Φ x - Lg x) MeasureTheory.volume (1 / 2 : ℝ) 2 :=
      (hΦc.sub hLc).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (hLc.intervalIntegrable _ _) hEi]
    congr 1
    ext x
    ring
  have hI1 := hC₁ τ hτ fun x _ => hg x
  have hI2 : ‖∫ x in (1 / 2 : ℝ)..2, (Φ x - Lg x)‖ ≤ (m + C₂) * Real.log τ * |2 - 1 / 2| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => hpt x (by
      rw [uIoc_of_le (by norm_num)] at hx
      exact ⟨hx.1.le, hx.2⟩)
  show |(∫ x in (1 / 2 : ℝ)..2, Φ x).im| ≤ _
  rw [hsplit, Complex.add_im]
  have hI3 := Complex.abs_im_le_norm (∫ x in (1 / 2 : ℝ)..2, (Φ x - Lg x))
  have hI1' : |(∫ x in (1 / 2 : ℝ)..2, Lg x).im| ≤ C₁ * Real.log τ := hI1
  norm_num at hI2
  calc |(∫ x in (1 / 2 : ℝ)..2, Lg x).im + (∫ x in (1 / 2 : ℝ)..2, (Φ x - Lg x)).im|
      ≤ |(∫ x in (1 / 2 : ℝ)..2, Lg x).im| + |(∫ x in (1 / 2 : ℝ)..2, (Φ x - Lg x)).im| :=
        abs_add_le _ _
    _ ≤ C₁ * Real.log τ + (m + C₂) * Real.log τ * (3 / 2) := by linarith
    _ = (C₁ + 3 / 2 * (m + C₂)) * Real.log τ := by ring

theorem vert_xi (h : Continuation a A m g) (he : GlobalEuler a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, degY A ≤ y →
      |(logDeriv (xi A m g) (((2 : ℝ) : ℂ) + y * I)).re - A.degree / 2 * Real.log y| ≤ C := by
  obtain ⟨K, hK⟩ := logDeriv_g_bdd h he
  obtain ⟨C, hC⟩ := re_logDeriv_factor_two A
  refine ⟨m + |C| + |K|, by positivity, fun y hy => ?_⟩
  set s : ℂ := ((2 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = 2 := by simp [hs]
  have hg : g s ≠ 0 := h.ne_zero_right he (by rw [hsre]; norm_num)
  rw [logDeriv_xi_eq h (by rw [hsre]; norm_num) hg]
  have h1 : |((m : ℂ) / s).re| ≤ m := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_natCast]
    refine div_le_self (Nat.cast_nonneg m) ?_
    have := Complex.re_le_norm s
    linarith
  have h2 : |(logDeriv A.factor s).re - A.degree / 2 * Real.log y| ≤ |C| := by
    have := hC y hy
    have e : s = (2 : ℂ) + y * I := by simp [hs]
    rw [e]
    exact this.trans (le_abs_self C)
  have h3 : |(logDeriv g s).re| ≤ |K| :=
    ((Complex.abs_re_le_norm _).trans (hK s (by rw [hsre]))).trans (le_abs_self K)
  rw [Complex.add_re, Complex.add_re]
  have e : ((m : ℂ) / s).re + (logDeriv A.factor s).re + (logDeriv g s).re -
      A.degree / 2 * Real.log y = ((m : ℂ) / s).re +
        ((logDeriv A.factor s).re - A.degree / 2 * Real.log y) + (logDeriv g s).re := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) h3).trans ?_
  linarith

theorem heights (h : Continuation a A m g) (he : GlobalEuler a) {t₀ U : ℝ}
    (hth : htop A + 1 ≤ t₀) (hU : 0 ≤ U) :
    ∃ τ₁ τ₂ : ℝ, t₀ - 1 < τ₁ ∧ τ₁ < t₀ ∧ t₀ + U < τ₂ ∧ τ₂ < t₀ + U + 1 ∧
      (∀ x : ℝ, g (x + τ₁ * I) ≠ 0) ∧ (∀ x : ℝ, g (x + τ₂ * I) ≠ 0) := by
  have hfinM : (Rectangle ((-1 : ℂ) + (t₀ - 1 : ℝ) * I) (2 + (t₀ + U + 1 : ℝ) * I) ∩
      {s | g s = 0}).Finite :=
    finite_zeros_compact h.entire (c := 2) (h.ne_zero_right he (by norm_num))
      (IsCompact.reProdIm isCompact_uIcc isCompact_uIcc)
  set E : Finset ℝ := hfinM.toFinset.image Complex.im with hE
  have havoid : ∀ τ : ℝ, t₀ - 1 < τ → τ < t₀ + U + 1 → τ ∉ E → ∀ x : ℝ, g (x + τ * I) ≠ 0 := by
    intro τ h1 h2 hτE x h0
    apply hτE
    have him : ((x : ℂ) + τ * I).im = τ := by simp
    have hre : ((x : ℂ) + τ * I).re = x := by simp
    have hs := zero_strip h he (s := (x : ℂ) + τ * I) (by rw [him]; linarith) h0
    rw [hre] at hs
    rw [hE, Finset.mem_image]
    refine ⟨(x : ℂ) + τ * I, ?_, him⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, h0⟩
    have e1 : ((-1 : ℂ) + (t₀ - 1 : ℝ) * I).re = -1 := by simp
    have e2 : ((-1 : ℂ) + (t₀ - 1 : ℝ) * I).im = t₀ - 1 := by simp
    have e3 : ((2 : ℂ) + (t₀ + U + 1 : ℝ) * I).re = 2 := by simp
    have e4 : ((2 : ℂ) + (t₀ + U + 1 : ℝ) * I).im = t₀ + U + 1 := by simp
    simp only [Rectangle, mem_reProdIm, e1, e2, e3, e4, hre, him]
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by linarith)]
    exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, h1.le, h2.le⟩
  obtain ⟨τ₁, ⟨h1a, h1b⟩, h1E⟩ :=
    (Set.Ioo_infinite (show t₀ - 1 < t₀ by linarith)).exists_notMem_finset E
  obtain ⟨τ₂, ⟨h2a, h2b⟩, h2E⟩ :=
    (Set.Ioo_infinite (show t₀ + U < t₀ + U + 1 by linarith)).exists_notMem_finset E
  exact ⟨τ₁, τ₂, h1a, h1b, h2a, h2b, havoid τ₁ h1a (by linarith) h1E,
    havoid τ₂ (by linarith) h2b h2E⟩

theorem window_sum (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 3 ≤ c → htop A + 1 ≤ c → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, g ρ = 0 ∧ |ρ.im - c| ≤ 1 / 2) →
        (∑ ρ ∈ S, (analyticOrderNatAt g ρ : ℝ)) ≤ C * Real.log c := by
  obtain ⟨Cw, hCw⟩ := local_count h ha he
  refine ⟨|Cw|, abs_nonneg _, fun c hc hch S hS => ?_⟩
  refine (hCw c hc S fun ρ hρ => ?_).trans
    (mul_le_mul_of_nonneg_right (le_abs_self Cw) (Real.log_nonneg (by linarith)))
  obtain ⟨h0, hi⟩ := hS ρ hρ
  have hs := zero_strip h he (by linarith [(abs_le.mp hi).1]) h0
  refine ⟨h0, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  have e1 : (ρ - (2 + c * I)).re = ρ.re - 2 := by simp
  have e2 : (ρ - (2 + c * I)).im = ρ.im - c := by simp
  rw [e1, e2]
  have ha1 : |ρ.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  linarith

theorem vert_int (h : Continuation a A m g) (he : GlobalEuler a) :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t₀ τ₁ τ₂ : ℝ, 4 ≤ t₀ → degY A ≤ τ₁ → t₀ - 1 ≤ τ₁ → τ₁ ≤ τ₂ →
      τ₂ ≤ 3 * t₀ →
        |(∫ y in τ₁..τ₂, logDeriv (xi A m g) (((2 : ℝ) : ℂ) + y * I)).re -
          (τ₂ - τ₁) * (A.degree / 2 * Real.log t₀)| ≤ K₁ * (τ₂ - τ₁) := by
  obtain ⟨Cv, hCv0, hCv⟩ := vert_xi h he
  have hd0 : 0 ≤ A.degree := by
    unfold Archimedean.degree
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (A.hw j).le)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨Cv + A.degree * Real.log 3, by positivity,
    fun t₀ τ₁ τ₂ ht hτd hτ1 h12 hτ2 => ?_⟩
  set F₂ : ℝ → ℂ := fun y => logDeriv (xi A m g) (((2 : ℝ) : ℂ) + y * I) with hF₂
  have hF₂c : Continuous F₂ := by
    refine logDeriv_cont (xi_differentiable h) (by fun_prop) fun y => ?_
    exact xi_ne_zero_of_one_lt h he (by simp)
  have hRe : (∫ y in τ₁..τ₂, F₂ y).re = ∫ y in τ₁..τ₂, (F₂ y).re := by
    have := intervalIntegral.intervalIntegral_re
      (hF₂c.intervalIntegrable (μ := MeasureTheory.volume) τ₁ τ₂)
    simp only [RCLike.re_to_complex] at this
    exact this.symm
  have hpt : ∀ y ∈ Set.uIoc τ₁ τ₂,
      ‖(F₂ y).re - A.degree / 2 * Real.log t₀‖ ≤ Cv + A.degree * Real.log 3 := by
    intro y hy
    rw [uIoc_of_le h12] at hy
    have hv := hCv y (by linarith [hy.1])
    have hyp : 0 < y := by linarith [hy.1]
    have hlr : |Real.log y - Real.log t₀| ≤ Real.log 3 := by
      rw [← Real.log_div hyp.ne' (by linarith), abs_le]
      constructor
      · have h1 : Real.log (1 / 3) ≤ Real.log (y / t₀) :=
          Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by linarith)]; linarith [hy.1])
        rw [one_div, Real.log_inv] at h1
        linarith
      · exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; linarith [hy.2])
    rw [Real.norm_eq_abs]
    have e : (F₂ y).re - A.degree / 2 * Real.log t₀ =
        ((F₂ y).re - A.degree / 2 * Real.log y) + A.degree / 2 * (Real.log y - Real.log t₀) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ A.degree / 2)]
    have h3 : A.degree / 2 * |Real.log y - Real.log t₀| ≤ A.degree * Real.log 3 := by
      nlinarith [abs_nonneg (Real.log y - Real.log t₀)]
    have hv' : |(F₂ y).re - A.degree / 2 * Real.log y| ≤ Cv := hv
    linarith
  have hc : Continuous fun y => (F₂ y).re := Complex.continuous_re.comp hF₂c
  have := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ τ₂ - τ₁)] at this
  show |(∫ y in τ₁..τ₂, F₂ y).re - _| ≤ _
  rw [hRe]
  linarith

theorem rect_bound (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t₀ U τ₁ τ₂ : ℝ, max (htop A + 1) (degY A + 1) ≤ t₀ → 4 ≤ t₀ →
      1 ≤ U → U ≤ t₀ → t₀ - 1 < τ₁ → τ₁ < t₀ → t₀ + U < τ₂ → τ₂ < t₀ + U + 1 →
      (∀ x : ℝ, g (x + τ₁ * I) ≠ 0) → (∀ x : ℝ, g (x + τ₂ * I) ≠ 0) →
      ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ g ρ = 0 ∧ τ₁ ≤ ρ.im ∧ ρ.im ≤ τ₂) ∧
        |∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) - A.degree / (2 * Real.pi) * U * Real.log t₀| ≤
          C₀ * (U + Real.log t₀) := by
  obtain ⟨Ch, hCh⟩ := horiz_xi h ha he
  obtain ⟨K₁, hK₁0, hK₁⟩ := vert_int h he
  have hd0 : 0 ≤ A.degree := by
    unfold Archimedean.degree
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (A.hw j).le)
  refine ⟨3 * |Ch| + 3 * K₁ + A.degree, by positivity,
    fun t₀ U τ₁ τ₂ ht ht4 hU hUt h1a h1b h2a h2b hg₁ hg₂ => ?_⟩
  have hth : htop A + 1 ≤ t₀ := le_trans (le_max_left _ _) ht
  have htd : degY A + 1 ≤ t₀ := le_trans (le_max_right _ _) ht
  have hτ₁h : htop A < τ₁ := by linarith
  obtain ⟨Z, hZ, hid⟩ := rect_count h he (by linarith : τ₁ ≤ τ₂) hτ₁h hg₁ hg₂
  refine ⟨Z, hZ, ?_⟩
  set N : ℝ := ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) with hN
  have hlog : 1 ≤ Real.log t₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlτ₁ : Real.log τ₁ ≤ Real.log t₀ := Real.log_le_log (by linarith) h1b.le
  have hlτ₁0 : 0 ≤ Real.log τ₁ := Real.log_nonneg (by linarith)
  have hlτ₂ : Real.log τ₂ ≤ 2 * Real.log t₀ := by
    have h1 : Real.log τ₂ ≤ Real.log (3 * t₀) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have : Real.log 3 ≤ Real.log t₀ := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlτ₂0 : 0 ≤ Real.log τ₂ := Real.log_nonneg (by linarith)
  set J₁ : ℝ := (∫ x in (1 / 2 : ℝ)..2, logDeriv (xi A m g) (x + τ₁ * I)).im with hJ₁d
  set J₂ : ℝ := (∫ x in (1 / 2 : ℝ)..2, logDeriv (xi A m g) (x + τ₂ * I)).im with hJ₂d
  set V : ℝ := (∫ y in τ₁..τ₂, logDeriv (xi A m g) (((2 : ℝ) : ℂ) + y * I)).re with hVd
  have hJ₁ : |J₁| ≤ |Ch| * Real.log t₀ :=
    (hCh τ₁ (by linarith) hτ₁h hg₁).trans ((mul_le_mul_of_nonneg_right (le_abs_self Ch) hlτ₁0).trans
      (mul_le_mul_of_nonneg_left hlτ₁ (abs_nonneg Ch)))
  have hJ₂ : |J₂| ≤ 2 * |Ch| * Real.log t₀ := by
    refine (hCh τ₂ (by linarith) (by linarith) hg₂).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self Ch) hlτ₂0).trans ?_)
    have := mul_le_mul_of_nonneg_left hlτ₂ (abs_nonneg Ch)
    linarith
  have hV : |V - (τ₂ - τ₁) * (A.degree / 2 * Real.log t₀)| ≤ K₁ * (τ₂ - τ₁) :=
    hK₁ t₀ τ₁ τ₂ ht4 (by linarith) h1a.le (by linarith) (by linarith)
  have hX : 0 ≤ A.degree / 2 * Real.log t₀ := by positivity
  have hd1 : (τ₂ - τ₁ - U) * (A.degree / 2 * Real.log t₀) ≤ 2 * (A.degree / 2 * Real.log t₀) :=
    mul_le_mul_of_nonneg_right (by linarith) hX
  have hd2 : 0 ≤ (τ₂ - τ₁ - U) * (A.degree / 2 * Real.log t₀) :=
    mul_nonneg (by linarith) hX
  have hK : K₁ * (τ₂ - τ₁) ≤ K₁ * (U + 2) := mul_le_mul_of_nonneg_left (by linarith) hK₁0
  have hmainR : |Real.pi * N - A.degree / 2 * U * Real.log t₀| ≤
      3 * |Ch| * Real.log t₀ + K₁ * (U + 2) + A.degree * Real.log t₀ := by
    rw [hid]
    rw [abs_le] at hJ₁ hJ₂ hV ⊢
    constructor <;> nlinarith
  have hpi := Real.pi_gt_three
  have e : Real.pi * N - A.degree / 2 * U * Real.log t₀ =
      Real.pi * (N - A.degree / (2 * Real.pi) * U * Real.log t₀) := by
    field_simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos] at hmainR
  have h0 := abs_nonneg (N - A.degree / (2 * Real.pi) * U * Real.log t₀)
  have hle : |N - A.degree / (2 * Real.pi) * U * Real.log t₀| ≤
      3 * |Ch| * Real.log t₀ + K₁ * (U + 2) + A.degree * Real.log t₀ := by
    nlinarith
  refine hle.trans ?_
  have hCh0 := abs_nonneg Ch
  nlinarith

theorem zerosIn_split {Z : Finset ℂ} {τ₁ τ₂ t₀ U : ℝ} (hU : 0 ≤ U) (h1 : τ₁ ≤ t₀)
    (h2 : t₀ + U ≤ τ₂) (hZ : ∀ ρ, ρ ∈ Z ↔ g ρ = 0 ∧ τ₁ ≤ ρ.im ∧ ρ.im ≤ τ₂) :
    ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) = zerosIn g t₀ U +
      ∑ ρ ∈ Z.filter (fun ρ => ρ.im < t₀), (analyticOrderNatAt g ρ : ℝ) +
      ∑ ρ ∈ Z.filter (fun ρ => t₀ + U < ρ.im), (analyticOrderNatAt g ρ : ℝ) := by
  have hz : zerosIn g t₀ U =
      ∑ ρ ∈ Z.filter (fun ρ => t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U), (analyticOrderNatAt g ρ : ℝ) := by
    unfold zerosIn
    refine finsum_cond_eq_sum_of_cond_iff _ fun {ρ} _ => ?_
    rw [Finset.mem_filter, hZ]
    constructor
    · rintro ⟨h0, h3, h4⟩
      exact ⟨⟨h0, by linarith, by linarith⟩, h3, h4⟩
    · rintro ⟨⟨h0, -, -⟩, h3, h4⟩
      exact ⟨h0, h3, h4⟩
  rw [hz, ← Finset.sum_filter_add_sum_filter_not Z (fun ρ => t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U),
    ← Finset.sum_filter_add_sum_filter_not (Z.filter fun ρ => ¬(t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U))
      (fun ρ => ρ.im < t₀), Finset.filter_filter, Finset.filter_filter]
  have e1 : Z.filter (fun ρ => ¬(t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U) ∧ ρ.im < t₀) =
      Z.filter (fun ρ => ρ.im < t₀) := by
    apply Finset.filter_congr
    intro ρ _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun h' => by linarith [h'.1], h⟩
  have e2 : Z.filter (fun ρ => ¬(t₀ ≤ ρ.im ∧ ρ.im ≤ t₀ + U) ∧ ¬ρ.im < t₀) =
      Z.filter (fun ρ => t₀ + U < ρ.im) := by
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨h3, h4⟩
      push Not at h4
      by_contra h5
      push Not at h5
      exact h3 ⟨h4, h5⟩
    · intro h
      exact ⟨fun h' => by linarith [h'.2], by push Not; linarith⟩
  rw [e1, e2]
  ring

end ZeroCount

open ZeroCount in
theorem Continuation.rvm {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ C T₀ : ℝ, ∀ t₀ U : ℝ, T₀ ≤ t₀ → 1 ≤ U → U ≤ t₀ →
      |zerosIn g t₀ U - A.degree / (2 * Real.pi) * U * Real.log t₀| ≤ C * (U + Real.log t₀) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := rect_bound h ha he
  obtain ⟨Cw, hCw0, hCw⟩ := window_sum h ha he
  refine ⟨C₀ + 3 * Cw, max (max (htop A + 2) (degY A + 1)) 4, fun t₀ U ht₀ hU hUt => ?_⟩
  have ht4 : 4 ≤ t₀ := le_trans (le_max_right _ _) ht₀
  have ht2 : max (htop A + 2) (degY A + 1) ≤ t₀ := le_trans (le_max_left _ _) ht₀
  have hth : htop A + 2 ≤ t₀ := le_trans (le_max_left _ _) ht2
  have htd : degY A + 1 ≤ t₀ := le_trans (le_max_right _ _) ht2
  have ht1 : max (htop A + 1) (degY A + 1) ≤ t₀ := max_le (by linarith) htd
  obtain ⟨τ₁, τ₂, h1a, h1b, h2a, h2b, hg₁, hg₂⟩ :=
    heights (t₀ := t₀) (U := U) h he (by linarith) (by linarith)
  obtain ⟨Z, hZ, hN⟩ := hC₀ t₀ U τ₁ τ₂ ht1 ht4 hU hUt h1a h1b h2a h2b hg₁ hg₂
  have hsp := zerosIn_split (g := g) (by linarith) h1b.le h2a.le hZ
  have hlog : 1 ≤ Real.log t₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlow := hCw (t₀ - 1 / 2) (by linarith) (by linarith) (Z.filter fun ρ => ρ.im < t₀) (by
    intro ρ hρ
    rw [Finset.mem_filter, hZ] at hρ
    obtain ⟨⟨h0, h3, -⟩, h4⟩ := hρ
    exact ⟨h0, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  have hhigh := hCw (t₀ + U + 1 / 2) (by linarith) (by linarith)
    (Z.filter fun ρ => t₀ + U < ρ.im) (by
      intro ρ hρ
      rw [Finset.mem_filter, hZ] at hρ
      obtain ⟨⟨h0, -, h3⟩, h4⟩ := hρ
      exact ⟨h0, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
  have hl1 : Real.log (t₀ - 1 / 2) ≤ Real.log t₀ := Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log (t₀ + U + 1 / 2) ≤ 2 * Real.log t₀ := by
    have h1 : Real.log (t₀ + U + 1 / 2) ≤ Real.log (3 * t₀) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have : Real.log 3 ≤ Real.log t₀ := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlow' := hlow.trans (mul_le_mul_of_nonneg_left hl1 hCw0)
  have hhigh' := hhigh.trans (mul_le_mul_of_nonneg_left hl2 hCw0)
  have hlow0 : 0 ≤ ∑ ρ ∈ Z.filter (fun ρ => ρ.im < t₀), (analyticOrderNatAt g ρ : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hhigh0 : 0 ≤ ∑ ρ ∈ Z.filter (fun ρ => t₀ + U < ρ.im), (analyticOrderNatAt g ρ : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [hsp] at hN
  rw [abs_le] at hN ⊢
  have hU0 : 0 ≤ U := by linarith
  constructor <;> nlinarith

theorem Continuation.zerosIn_le_log {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (ha : a 1 = 1) (he : GlobalEuler a) :
    ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t → zerosIn g t 1 ≤ C * Real.log t := by
  obtain ⟨C, T₀, hC⟩ := h.rvm ha he
  refine ⟨A.degree / (2 * Real.pi) + 2 * |C|, max T₀ 3, fun t ht => ?_⟩
  have ht3 : 3 ≤ t := le_trans (le_max_right _ _) ht
  have hlog : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have := hC t 1 (le_trans (le_max_left _ _) ht) le_rfl (by linarith)
  rw [abs_le] at this
  have hC' : C * (1 + Real.log t) ≤ |C| * (1 + Real.log t) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  nlinarith [abs_nonneg C]

end Selberg

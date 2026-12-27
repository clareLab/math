module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate

namespace Selberg

def trigammaSeries (z : ℂ) : ℂ := ∑' n : ℕ, ((z + n) ^ 2)⁻¹

def digammaSeries (z : ℂ) : ℂ := ∑' n : ℕ, (((n : ℂ) + 1)⁻¹ - (z + n)⁻¹)

theorem summable_inv_add_sq {c : ℝ} (hc : 0 < c) : Summable (fun n : ℕ => ((c + n) ^ 2)⁻¹) := by
  have h := (Real.summable_one_div_nat_add_rpow c 2).mpr one_lt_two
  refine h.congr (fun n => ?_)
  rw [abs_of_pos (by positivity), Real.rpow_two, one_div, add_comm]

theorem norm_add_nat_ge_re {w : ℂ} {c : ℝ} (hw : c ≤ w.re) (n : ℕ) : c + n ≤ ‖w + n‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [Complex.add_re, Complex.natCast_re]
  linarith

theorem norm_inv_add_sq_le {w : ℂ} {c : ℝ} (hc : 0 < c) (hw : c ≤ w.re) (n : ℕ) :
    ‖((w + n) ^ 2)⁻¹‖ ≤ ((c + n) ^ 2)⁻¹ := by
  rw [norm_inv, norm_pow]
  have := norm_add_nat_ge_re hw n
  gcongr

theorem add_nat_ne_zero {w : ℂ} (hw : 0 < w.re) (n : ℕ) : w + n ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem trigammaSeries_differentiableOn {c : ℝ} (hc : 0 < c) :
    DifferentiableOn ℂ trigammaSeries {w : ℂ | c < w.re} := by
  have hU : IsOpen {w : ℂ | c < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_inv_add_sq hc) (fun n => ?_) hU
    (fun n w hw => norm_inv_add_sq_le hc (le_of_lt hw) n)
  intro w hw
  have h0 : w + n ≠ 0 := add_nat_ne_zero (hc.trans hw) n
  have : DifferentiableAt ℂ (fun w : ℂ => ((w + n) ^ 2)⁻¹) w :=
    (((differentiableAt_id (x := w)).add_const (n : ℂ)).pow 2).inv (pow_ne_zero 2 h0)
  exact this.differentiableWithinAt

theorem trigammaSeries_differentiableAt {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ trigammaSeries z :=
  (trigammaSeries_differentiableOn (half_pos hz)).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith))

theorem trigammaSeries_summable_norm {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => ‖((z + n) ^ 2)⁻¹‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_inv_add_sq_le hz le_rfl n)
    (summable_inv_add_sq hz)

theorem trigammaSeries_norm_le {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : c ≤ z.re) :
    ‖trigammaSeries z‖ ≤ ∑' n : ℕ, ((c + n) ^ 2)⁻¹ := by
  refine (norm_tsum_le_tsum_norm (trigammaSeries_summable_norm (hc.trans_le hz))).trans ?_
  exact Summable.tsum_le_tsum (fun n => norm_inv_add_sq_le hc hz n)
    (trigammaSeries_summable_norm (hc.trans_le hz)) (summable_inv_add_sq hc)

theorem digammaSeries_term_eq {w : ℂ} (n : ℕ) (hw : w + n ≠ 0) :
    ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹ = (w - 1) * (((n : ℂ) + 1) * (w + n))⁻¹ := by
  have h1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

theorem digammaSeries_hasDerivAt {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt digammaSeries (trigammaSeries z) z := by
  set c := z.re / 2
  have hc : 0 < c := half_pos hz
  set R := ‖z‖ + 1
  set U := {w : ℂ | c < w.re} ∩ Metric.ball 0 R
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hzU : z ∈ U := ⟨by simp [c]; linarith, by simp [R]⟩
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  have hb : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖((n : ℂ) + 1)⁻¹ - (w + n)⁻¹‖ ≤ (R + 1) * ((c' + n) ^ 2)⁻¹ := by
    intro n w hw
    have hwre : c < w.re := hw.1
    have hwR : ‖w‖ < R := by simpa using hw.2
    have h0 : w + n ≠ 0 := add_nat_ne_zero (hc.trans hwre) n
    rw [digammaSeries_term_eq n h0, norm_mul, norm_inv, norm_mul]
    have h1 : ‖w - 1‖ ≤ R + 1 := (norm_sub_le _ _).trans (by simp; linarith)
    have h2 : c' + n ≤ ‖(n : ℂ) + 1‖ := by
      rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [min_le_right c 1]
    have h3 : c' + n ≤ ‖w + n‖ := (norm_add_nat_ge_re (le_of_lt (lt_of_le_of_lt (min_le_left c 1) hwre)) n)
    have h4 : (c' + n) ^ 2 ≤ ‖(n : ℂ) + 1‖ * ‖w + n‖ := by
      rw [sq]; exact mul_le_mul h2 h3 (by positivity) (by positivity)
    gcongr
  have hsum : Summable (fun n : ℕ => (R + 1) * ((c' + n) ^ 2)⁻¹) :=
    (summable_inv_add_sq hc').mul_left _
  have hdiff : ∀ n : ℕ, DifferentiableOn ℂ (fun w : ℂ => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) U := by
    intro n w hw
    have h0 : w + n ≠ 0 := add_nat_ne_zero (hc.trans hw.1) n
    have : DifferentiableAt ℂ (fun w : ℂ => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) w :=
      (((differentiableAt_id (x := w)).add_const (n : ℂ)).inv h0).const_sub _
    exact this.differentiableWithinAt
  have hD := Complex.differentiableOn_tsum_of_summable_norm hsum hdiff hU hb
  have hS := Complex.hasSum_deriv_of_summable_norm hsum hdiff hU hb hzU
  have hderiv : ∀ n : ℕ, deriv (fun w : ℂ => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) z = ((z + n) ^ 2)⁻¹ := by
    intro n
    have h0 : z + n ≠ 0 := add_nat_ne_zero hz n
    have h : HasDerivAt (fun w : ℂ => ((n : ℂ) + 1)⁻¹ - (w + n)⁻¹) (-(-1 / (z + n) ^ 2)) z :=
      (((hasDerivAt_id z).add_const (n : ℂ)).inv h0).const_sub (((n : ℂ) + 1)⁻¹)
    rw [h.deriv]
    field_simp
  simp only [hderiv] at hS
  have hdz : DifferentiableAt ℂ digammaSeries z := hD.differentiableAt (hU.mem_nhds hzU)
  have heq : deriv digammaSeries z = trigammaSeries z := hS.tsum_eq.symm
  have := hdz.hasDerivAt
  rwa [heq] at this

theorem slitPlane_ne_neg_nat {z : ℂ} (hz : z ∈ Complex.slitPlane) (m : ℕ) : z ≠ -m := by
  intro h
  rw [h, Complex.mem_slitPlane_iff] at hz
  have h1 : (-(m : ℂ)).re = -m := by simp
  have h2 : (-(m : ℂ)).im = 0 := by simp
  rcases hz with h | h
  · rw [h1] at h; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  · exact h h2

theorem add_nat_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) (k : ℕ) :
    z + k ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
  rcases hz with h | h
  · left; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  · right; exact h

theorem mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl hz)

theorem Gamma_hasDerivAt_digamma {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.Gamma (Complex.digamma z * Complex.Gamma z) z := by
  have hd := Complex.differentiableAt_Gamma z (slitPlane_ne_neg_nat hz)
  have hne := Complex.Gamma_ne_zero (slitPlane_ne_neg_nat hz)
  rw [Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ hne]
  exact hd.hasDerivAt

theorem Gamma_analyticOnNhd : AnalyticOnNhd ℂ Complex.Gamma Complex.slitPlane := by
  have h : DifferentiableOn ℂ Complex.Gamma Complex.slitPlane := fun z hz =>
    (Complex.differentiableAt_Gamma z (slitPlane_ne_neg_nat hz)).differentiableWithinAt
  exact h.analyticOnNhd Complex.isOpen_slitPlane

theorem digamma_analyticOnNhd : AnalyticOnNhd ℂ Complex.digamma Complex.slitPlane := by
  have h : Complex.digamma = fun z => deriv Complex.Gamma z / Complex.Gamma z := by
    funext z; rfl
  rw [h]
  exact Gamma_analyticOnNhd.deriv.div Gamma_analyticOnNhd
    (fun z hz => Complex.Gamma_ne_zero (slitPlane_ne_neg_nat hz))

theorem digamma_differentiableAt {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ Complex.digamma z :=
  (digamma_analyticOnNhd z hz).differentiableAt

theorem deriv_digamma_analyticOnNhd : AnalyticOnNhd ℂ (deriv Complex.digamma) Complex.slitPlane :=
  digamma_analyticOnNhd.deriv

theorem digamma_succ_eq {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.digamma (z + 1) = Complex.digamma z + z⁻¹ :=
  Complex.digamma_apply_add_one z (slitPlane_ne_neg_nat hz)

theorem deriv_digamma_add_one {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv Complex.digamma (z + 1) = deriv Complex.digamma z - (z ^ 2)⁻¹ := by
  have he : (fun w => Complex.digamma (w + 1)) =ᶠ[𝓝 z] fun w => Complex.digamma w + w⁻¹ := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with w hw
    exact digamma_succ_eq hw
  have h0 : z ≠ 0 := by simpa using slitPlane_ne_neg_nat hz 0
  have h1 : deriv (fun w => Complex.digamma (w + 1)) z = deriv Complex.digamma (z + 1) :=
    deriv_comp_add_const _ _ _
  have h2 : HasDerivAt (fun w => Complex.digamma w + w⁻¹) (deriv Complex.digamma z + -(z ^ 2)⁻¹) z :=
    (digamma_differentiableAt hz).hasDerivAt.add (hasDerivAt_inv h0)
  rw [← h1, he.deriv_eq, h2.deriv]
  ring

theorem trigammaSeries_summable (z : ℂ) : Summable (fun n : ℕ => ((z + n) ^ 2)⁻¹) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (-z.re)
  rw [← summable_nat_add_iff k]
  have hre : 0 < (z + k).re := by simp; linarith
  refine (trigammaSeries_summable_norm hre).of_norm.congr (fun n => ?_)
  push_cast
  ring_nf

theorem trigammaSeries_add_one (z : ℂ) :
    trigammaSeries (z + 1) = trigammaSeries z - (z ^ 2)⁻¹ := by
  unfold trigammaSeries
  rw [(trigammaSeries_summable z).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  rw [add_sub_cancel_left]
  congr 1
  funext n
  ring_nf

def trigammaDefect (z : ℂ) : ℂ := deriv Complex.digamma z - trigammaSeries z

theorem trigammaDefect_add_one {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    trigammaDefect (z + 1) = trigammaDefect z := by
  unfold trigammaDefect
  rw [deriv_digamma_add_one hz, trigammaSeries_add_one]
  ring

theorem trigammaDefect_add_nat {z : ℂ} (hz : z ∈ Complex.slitPlane) (k : ℕ) :
    trigammaDefect (z + k) = trigammaDefect z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, trigammaDefect_add_one (add_nat_mem_slitPlane hz k), ih]

theorem deriv_im_zero {F : ℂ → ℂ} {x : ℝ} (hF : DifferentiableAt ℂ F x)
    (h : ∀ᶠ u : ℝ in 𝓝 x, (F u).im = 0) : (deriv F x).im = 0 := by
  have h1 : HasDerivAt (fun u : ℝ => F u) (deriv F x) x := hF.hasDerivAt.comp_ofReal
  have h2 : HasDerivAt (fun u : ℝ => (F u).im) (deriv F x).im x := by
    have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1
    exact this
  have h3 : HasDerivAt (fun u : ℝ => (F u).im) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h
  exact h2.unique h3

theorem digamma_real_im {x : ℝ} (hx : 0 < x) : (Complex.digamma x).im = 0 := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  have hd : (deriv Complex.Gamma x).im = 0 :=
    deriv_im_zero (Complex.differentiableAt_Gamma _ (slitPlane_ne_neg_nat hx'))
      (Eventually.of_forall fun u => by rw [Complex.Gamma_ofReal]; simp)
  rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_im, hd, zero_div]

theorem deriv_digamma_real_im {x : ℝ} (hx : 0 < x) : (deriv Complex.digamma x).im = 0 :=
  deriv_im_zero (digamma_differentiableAt (Complex.ofReal_mem_slitPlane.mpr hx))
    (by filter_upwards [Ioi_mem_nhds hx] with u hu using digamma_real_im hu)

theorem trigammaSeries_real_im (x : ℝ) : (trigammaSeries x).im = 0 := by
  unfold trigammaSeries
  have : (fun n : ℕ => (((x : ℂ) + n) ^ 2)⁻¹) = fun n : ℕ => (((((x + n) ^ 2)⁻¹ : ℝ)) : ℂ) := by
    funext n; push_cast; ring
  rw [this, ← Complex.ofReal_tsum, Complex.ofReal_im]

theorem deriv_digamma_real_re_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ (deriv Complex.digamma x).re := by
  set f : ℝ → ℝ := fun t => (Complex.digamma t).re
  have hGd : ∀ t : ℝ, 0 < t → HasDerivAt Real.Gamma (deriv Complex.Gamma t).re t := by
    intro t ht
    have ht' : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
    have h := (Complex.differentiableAt_Gamma _ (slitPlane_ne_neg_nat ht')).hasDerivAt.real_of_complex
    have he : (fun u : ℝ => (Complex.Gamma u).re) = Real.Gamma := by
      funext u; rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rwa [he] at h
  have hlog : ∀ t : ℝ, 0 < t → HasDerivAt (Real.log ∘ Real.Gamma) (f t) t := by
    intro t ht
    have h := (hGd t ht).log (Real.Gamma_pos_of_pos ht).ne'
    convert h using 1
    · rfl
    show (Complex.digamma (t : ℂ)).re = (deriv Complex.Gamma t).re / Real.Gamma t
    rw [Complex.digamma_def, logDeriv_apply, Complex.Gamma_ofReal, Complex.div_ofReal_re]
  have hmono : MonotoneOn f (Ioi 0) := by
    have h := Real.convexOn_log_Gamma.monotoneOn_deriv
      (fun t ht => (hlog t ht).differentiableAt)
    exact h.congr (fun t ht => (hlog t ht).deriv)
  have hfd : HasDerivAt f (deriv Complex.digamma x).re x :=
    (digamma_differentiableAt (Complex.ofReal_mem_slitPlane.mpr hx)).hasDerivAt.real_of_complex
  have h := hmono.derivWithin_nonneg (x := x)
  rwa [derivWithin_of_isOpen isOpen_Ioi hx, hfd.deriv] at h

theorem tsum_inv_add_sq_le {a : ℝ} (ha : 1 ≤ a) : ∑' n : ℕ, ((a + n) ^ 2)⁻¹ ≤ 2 / a := by
  have ha0 : 0 < a := by linarith
  have htel : HasSum (fun n : ℕ => (a + n)⁻¹ - (a + (n + 1 : ℕ))⁻¹) a⁻¹ := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hs : ∀ N : ℕ, ∑ i ∈ Finset.range N, ((a + i)⁻¹ - (a + (i + 1 : ℕ))⁻¹) = a⁻¹ - (a + N)⁻¹ := by
        intro N
        have := Finset.sum_range_sub' (fun i : ℕ => (a + i)⁻¹) N
        simpa using this
      simp only [hs]
      have ht : Tendsto (fun N : ℕ => (a + N)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop)
      simpa using ht.const_sub a⁻¹
    · intro n
      have : (a + (n + 1 : ℕ))⁻¹ ≤ (a + n)⁻¹ := by
        gcongr
        linarith
      linarith
  have hb : ∀ n : ℕ, ((a + n) ^ 2)⁻¹ ≤ 2 * ((a + n)⁻¹ - (a + (n + 1 : ℕ))⁻¹) := by
    intro n
    have h1 : 0 < a + n := by positivity
    have h2 : (a + (n + 1 : ℕ)) = a + n + 1 := by push_cast; ring
    rw [h2]
    have h3 : 2 * ((a + n)⁻¹ - (a + n + 1)⁻¹) - ((a + n) ^ 2)⁻¹ =
        (a + n - 1) / ((a + n) ^ 2 * (a + n + 1)) := by
      field_simp
      ring
    have h4 : 0 ≤ (a + n - 1) / ((a + n) ^ 2 * (a + n + 1)) :=
      div_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) (by positivity)
    linarith
  calc ∑' n : ℕ, ((a + n) ^ 2)⁻¹ ≤ ∑' n : ℕ, 2 * ((a + n)⁻¹ - (a + (n + 1 : ℕ))⁻¹) :=
        Summable.tsum_le_tsum hb (summable_inv_add_sq ha0) (htel.summable.mul_left 2)
    _ = 2 / a := by rw [tsum_mul_left, htel.tsum_eq, div_eq_mul_inv]

theorem trigammaSeries_norm_le_two_div {z : ℂ} (hz : 1 ≤ z.re) : ‖trigammaSeries z‖ ≤ 2 / z.re :=
  (trigammaSeries_norm_le (by linarith) le_rfl).trans (tsum_inv_add_sq_le hz)

theorem trigammaDefect_real_re_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ (trigammaDefect x).re := by
  have hx' : (x : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hx
  by_contra hneg
  push Not at hneg
  obtain ⟨N, hN'⟩ := exists_nat_gt (2 / (-(trigammaDefect x).re) + 1)
  have hN : 2 / (-(trigammaDefect x).re) < N := by linarith
  have hNpos : 1 < (N : ℝ) := by
    have : 0 < 2 / (-(trigammaDefect x).re) := div_pos two_pos (by linarith)
    linarith
  have h1 := trigammaDefect_add_nat hx' N
  have hre : ((x : ℂ) + N) = ((x + N : ℝ) : ℂ) := by push_cast; ring
  rw [hre] at h1
  have hxN : 0 < x + N := by linarith
  have h2 := deriv_digamma_real_re_nonneg hxN
  have h3 : ‖trigammaSeries ((x + N : ℝ) : ℂ)‖ ≤ 2 / (x + N) := by
    have := trigammaSeries_norm_le_two_div (z := ((x + N : ℝ) : ℂ)) (by simp; linarith)
    simpa using this
  have h4 : (trigammaDefect ((x + N : ℝ) : ℂ)).re ≥ -(2 / (x + N)) := by
    unfold trigammaDefect
    rw [Complex.sub_re]
    have := Complex.re_le_norm (trigammaSeries ((x + N : ℝ) : ℂ))
    linarith
  rw [h1] at h4
  have h5 : 2 / (x + N) < -(trigammaDefect x).re := by
    have hd : 0 < -(trigammaDefect x).re := by linarith
    rw [div_lt_iff₀ hxN]
    rw [div_lt_iff₀ hd] at hN
    nlinarith
  linarith

theorem digammaSeries_summable {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + n)⁻¹) := by
  set c' := min z.re 1
  have hc' : 0 < c' := lt_min hz one_pos
  refine Summable.of_norm_bounded ((summable_inv_add_sq hc').mul_left (‖z‖ + 1)) (fun n => ?_)
  have h0 : z + n ≠ 0 := add_nat_ne_zero hz n
  rw [digammaSeries_term_eq n h0, norm_mul, norm_inv, norm_mul]
  have h1 : ‖z - 1‖ ≤ ‖z‖ + 1 := (norm_sub_le _ _).trans (by simp)
  have h2 : c' + n ≤ ‖(n : ℂ) + 1‖ := by
    rw [show ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    linarith [min_le_right z.re 1]
  have h3 : c' + n ≤ ‖z + n‖ := norm_add_nat_ge_re (min_le_left _ _) n
  have h4 : (c' + n) ^ 2 ≤ ‖(n : ℂ) + 1‖ * ‖z + n‖ := by
    rw [sq]; exact mul_le_mul h2 h3 (by positivity) (by positivity)
  gcongr

theorem hasSum_inv_succ_sub : HasSum (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) 1 := by
  have hr : HasSum (fun n : ℕ => ((n : ℝ) + 1)⁻¹ - ((n : ℝ) + 2)⁻¹) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hs : ∀ N : ℕ, ∑ i ∈ Finset.range N, (((i : ℝ) + 1)⁻¹ - ((i : ℝ) + 2)⁻¹) =
          1 - ((N : ℝ) + 1)⁻¹ := by
        intro N
        have := Finset.sum_range_sub' (fun i : ℕ => ((i : ℝ) + 1)⁻¹) N
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, inv_one] at this
        rw [← this]
        congr 1
        funext i
        ring
      simp only [hs]
      have ht : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      simpa using ht.const_sub 1
    · intro n
      have : ((n : ℝ) + 2)⁻¹ ≤ ((n : ℝ) + 1)⁻¹ := by gcongr; linarith
      linarith
  have := Complex.hasSum_ofReal.mpr hr
  simpa using this

theorem digammaSeries_add_one {z : ℂ} (hz : 0 < z.re) :
    digammaSeries (z + 1) = digammaSeries z + z⁻¹ := by
  have hz1 : 0 < (z + 1).re := by simp; linarith
  have ha := digammaSeries_summable hz
  have hb := digammaSeries_summable hz1
  unfold digammaSeries
  rw [ha.tsum_eq_zero_add]
  have hshift : (fun n : ℕ => ((n : ℂ) + 1)⁻¹ - (z + 1 + n)⁻¹) =
      fun n : ℕ => ((((n + 1 : ℕ) : ℂ) + 1)⁻¹ - (z + ((n + 1 : ℕ) : ℂ))⁻¹) +
        (((n : ℂ) + 1)⁻¹ - ((n : ℂ) + 2)⁻¹) := by
    funext n
    push_cast
    ring_nf
  rw [hshift, (((summable_nat_add_iff 1).mpr ha)).tsum_add hasSum_inv_succ_sub.summable,
    hasSum_inv_succ_sub.tsum_eq]
  simp only [Nat.cast_zero, zero_add, inv_one, add_zero]
  ring

theorem trigammaDefect_real_eq_zero {s : ℝ} (hs : 0 < s) : trigammaDefect s = 0 := by
  set G : ℝ → ℝ := fun t => (Complex.digamma t - digammaSeries t).re
  have hGd : ∀ t : ℝ, 0 < t → HasDerivAt G (trigammaDefect t).re t := by
    intro t ht
    have ht' : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
    have h := ((digamma_differentiableAt ht').hasDerivAt.sub
      (digammaSeries_hasDerivAt (z := (t : ℂ)) (by simpa using ht))).real_of_complex
    exact h
  have hGp : ∀ t : ℝ, 0 < t → G (t + 1) = G t := by
    intro t ht
    have ht' : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
    simp only [G]
    push_cast
    rw [digamma_succ_eq ht', digammaSeries_add_one (by simpa using ht)]
    ring_nf
  have hmono : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hGd t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]; exact fun t ht => (hGd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hGd t ht).deriv]
      exact trigammaDefect_real_re_nonneg ht
  set x := max (s - 1 / 2) (s / 2)
  have hx0 : 0 < x := lt_max_of_lt_right (half_pos hs)
  have hxs : x < s := max_lt (by linarith) (by linarith)
  have hsx : s < x + 1 := by linarith [le_max_left (s - 1 / 2) (s / 2)]
  have hconst : ∀ u ∈ Ioo x (x + 1), G u = G x := by
    intro u hu
    have h1 : G x ≤ G u := hmono hx0 (hx0.trans hu.1) hu.1.le
    have h2 : G u ≤ G (x + 1) := hmono (hx0.trans hu.1) (by simp; linarith) hu.2.le
    rw [hGp x hx0] at h2
    linarith
  have h0 : HasDerivAt G 0 s := by
    apply (hasDerivAt_const s (G x)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hxs hsx] with u hu
    exact hconst u hu
  have hre : (trigammaDefect s).re = 0 := (hGd s hs).unique h0
  have him : (trigammaDefect s).im = 0 := by
    unfold trigammaDefect
    rw [Complex.sub_im, deriv_digamma_real_im hs, trigammaSeries_real_im]
    simp
  exact Complex.ext hre him

theorem trigammaDefect_eq_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : trigammaDefect z = 0 := by
  set U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hT : AnalyticOnNhd ℂ trigammaSeries U := by
    have : DifferentiableOn ℂ trigammaSeries U := fun w hw =>
      (trigammaSeries_differentiableAt hw).differentiableWithinAt
    exact this.analyticOnNhd hU
  have hD : AnalyticOnNhd ℂ trigammaDefect U := by
    have h1 : AnalyticOnNhd ℂ (deriv Complex.digamma) U :=
      deriv_digamma_analyticOnNhd.mono (fun w hw => mem_slitPlane_of_re_pos hw)
    exact h1.sub hT
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), trigammaDefect w = 0 := by
    have ht : Tendsto (fun n : ℕ => (((1 + 1 / ((n : ℝ) + 1)) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have h := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (1 : ℝ)
        rw [add_zero] at h
        have h' := (Complex.continuous_ofReal.tendsto 1).comp h
        rw [Complex.ofReal_one] at h'
        exact h'
      · refine Eventually.of_forall fun n => ?_
        simp only [mem_compl_iff, mem_singleton_iff]
        intro h
        have h2 := congrArg Complex.re h
        rw [Complex.ofReal_re, Complex.one_re] at h2
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    exact trigammaDefect_real_eq_zero (by positivity)
  have h := hD.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U]) hfreq
  exact h hz

theorem trigammaDefect_eq_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) : trigammaDefect z = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-z.re)
  rw [← trigammaDefect_add_nat hz N]
  exact trigammaDefect_eq_zero_of_re_pos (by simp; linarith)

theorem deriv_digamma_eq {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    deriv Complex.digamma z = trigammaSeries z := by
  have := trigammaDefect_eq_zero hz
  unfold trigammaDefect at this
  exact sub_eq_zero.mp this

theorem hasDerivAt_digamma {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt Complex.digamma (trigammaSeries z) z := by
  rw [← deriv_digamma_eq hz]
  exact (digamma_differentiableAt hz).hasDerivAt

theorem digamma_conj {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.digamma (conj z) = conj (Complex.digamma z) := by
  have hd := (Complex.differentiableAt_Gamma z (slitPlane_ne_neg_nat hz)).hasDerivAt.conj_conj
  have he : (conj ∘ Complex.Gamma ∘ conj : ℂ → ℂ) = Complex.Gamma := by
    funext w
    simp [Complex.Gamma_conj]
  rw [he] at hd
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, hd.deriv, Complex.Gamma_conj, map_div₀]

theorem trigammaSeries_conj (z : ℂ) : trigammaSeries (conj z) = conj (trigammaSeries z) := by
  unfold trigammaSeries
  rw [Complex.conj_tsum]
  congr 1
  funext n
  simp [map_inv₀, map_pow]

theorem norm_add_nat_sq (z : ℂ) (n : ℕ) : ‖z + n‖ ^ 2 = (z.re + n) ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

theorem arctan_step_le {a b : ℝ} (hb : 0 < b) :
    b / ((2 + 1 / (2 * b ^ 2)) * (a ^ 2 + b ^ 2)) ≤
      Real.arctan ((a + 1 / 2) / b) - Real.arctan ((a - 1 / 2) / b) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.arctan (t / b)) (b / (b ^ 2 + t ^ 2)) t := by
    intro t
    have h0 : HasDerivAt (fun t : ℝ => t / b) (1 / b) t := by
      simpa using (hasDerivAt_id t).div_const b
    have h := h0.arctan
    convert h using 1
    field_simp
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope (fun t => Real.arctan (t / b))
    (fun t => b / (b ^ 2 + t ^ 2)) (by linarith : a - 1 / 2 < a + 1 / 2)
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  rw [show a + 1 / 2 - (a - 1 / 2) = 1 by ring, div_one] at hξd
  rw [← hξd]
  have hδ : (ξ - a) ^ 2 ≤ 1 / 4 := by
    have h1 : |ξ - a| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [← sq_abs]
    nlinarith [abs_nonneg (ξ - a)]
  have hξ2 : ξ ^ 2 ≤ 2 * a ^ 2 + 1 / 2 := by nlinarith [sq_nonneg (2 * a - ξ)]
  apply div_le_div_of_nonneg_left hb.le (by positivity)
  set c := 1 / (2 * b ^ 2)
  have hc : 0 ≤ c := by positivity
  have hcb : b ^ 2 * c = 1 / 2 := by simp only [c]; field_simp
  nlinarith [mul_nonneg hc (sq_nonneg a), sq_nonneg b]

theorem trigammaSeries_norm_le_im {z : ℂ} (hb : 0 < |z.im|) :
    ‖trigammaSeries z‖ ≤ (2 + 1 / (2 * |z.im| ^ 2)) * Real.pi / |z.im| := by
  set b := |z.im|
  set K := 2 + 1 / (2 * b ^ 2)
  have hK : 0 < K := by positivity
  have hb2 : z.im ^ 2 = b ^ 2 := (sq_abs _).symm
  have hterm : ∀ n : ℕ, ‖((z + n) ^ 2)⁻¹‖ = 1 / ((z.re + n) ^ 2 + b ^ 2) := by
    intro n
    rw [norm_inv, norm_pow, norm_add_nat_sq, hb2, one_div]
  set f : ℕ → ℝ := fun n => Real.arctan ((z.re + n - 1 / 2) / b)
  have hstep : ∀ n : ℕ, ‖((z + n) ^ 2)⁻¹‖ ≤ K / b * (f (n + 1) - f n) := by
    intro n
    rw [hterm]
    have h := arctan_step_le (a := z.re + n) hb
    have e1 : f (n + 1) = Real.arctan ((z.re + n + 1 / 2) / b) := by
      simp only [f]; push_cast; ring_nf
    rw [e1]
    have hX : 0 < (z.re + n) ^ 2 + b ^ 2 := by positivity
    calc 1 / ((z.re + n) ^ 2 + b ^ 2) = K / b * (b / (K * ((z.re + n) ^ 2 + b ^ 2))) := by
          field_simp
      _ ≤ K / b * (Real.arctan ((z.re + n + 1 / 2) / b) - Real.arctan ((z.re + n - 1 / 2) / b)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖((z + n) ^ 2)⁻¹‖ ≤ K * Real.pi / b := by
    intro N
    refine (Finset.sum_le_sum (fun n _ => hstep n)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub f N]
    have h1 := Real.arctan_lt_pi_div_two ((z.re + N - 1 / 2) / b)
    have h2 := Real.neg_pi_div_two_lt_arctan ((z.re + (0 : ℕ) - 1 / 2) / b)
    have h3 : f N - f 0 ≤ Real.pi := by simp only [f]; linarith
    calc K / b * (f N - f 0) ≤ K / b * Real.pi := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = K * Real.pi / b := by ring
  have hsum : Summable (fun n : ℕ => ‖((z + n) ^ 2)⁻¹‖) :=
    summable_of_sum_range_le (fun _ => norm_nonneg _) hpart
  exact (norm_tsum_le_tsum_norm hsum).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) hpart)

theorem trigammaSeries_norm_le_of_one_le_im {z : ℂ} (hb : 1 / 16 ≤ |z.im|) :
    ‖trigammaSeries z‖ ≤ 600 / |z.im| := by
  have hb0 : 0 < |z.im| := by linarith
  refine (trigammaSeries_norm_le_im hb0).trans ?_
  apply div_le_div_of_nonneg_right _ hb0.le
  have h1 : 1 / (2 * |z.im| ^ 2) ≤ 128 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [Real.pi_le_four, Real.pi_pos]

theorem trigamma_term_im (z : ℂ) (n : ℕ) :
    (((z + n) ^ 2)⁻¹).im = -(2 * (z.re + n) * z.im) / ((z.re + n) ^ 2 + z.im ^ 2) ^ 2 := by
  rw [Complex.inv_im]
  have h1 : ((z + n) ^ 2).im = 2 * (z.re + n) * z.im := by
    simp [sq]
    ring
  have h2 : Complex.normSq ((z + n) ^ 2) = ((z.re + n) ^ 2 + z.im ^ 2) ^ 2 := by
    rw [map_pow, Complex.normSq_apply]
    simp
    ring
  rw [h1, h2]

theorem trigammaSeries_neg_im_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => 2 * (z.re + n) * z.im / ((z.re + n) ^ 2 + z.im ^ 2) ^ 2)
      (-(trigammaSeries z).im) := by
  have h := (Complex.hasSum_im (trigammaSeries_summable z).hasSum).neg
  have e : (fun n : ℕ => 2 * (z.re + n) * z.im / ((z.re + n) ^ 2 + z.im ^ 2) ^ 2) =
      fun n : ℕ => -(((z + n) ^ 2)⁻¹).im := by
    funext n
    rw [trigamma_term_im]
    ring
  rw [e]
  exact h

theorem trigammaSeries_im_nonpos {z : ℂ} (hx : 0 < z.re) (hy : 0 ≤ z.im) :
    (trigammaSeries z).im ≤ 0 := by
  have h := (trigammaSeries_neg_im_hasSum z).nonneg (fun n => by positivity)
  linarith

theorem sum_range_succ_cast (K : ℕ) : ∑ n ∈ Finset.range K, ((n : ℝ) + 1) = K * (K + 1) / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem trigammaSeries_neg_im_ge {z : ℂ} (hx : 1 ≤ z.re) (hy : 0 < z.im) :
    z.im / (16 * (z.re + z.im) ^ 2) ≤ -(trigammaSeries z).im := by
  have hS := trigammaSeries_neg_im_hasSum z
  rw [← hS.tsum_eq]
  set x := z.re
  set y := z.im
  set a : ℕ → ℝ := fun n => 2 * (x + n) * y / ((x + n) ^ 2 + y ^ 2) ^ 2
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have : 0 < x + n := by positivity
    positivity
  set K := ⌈x + y⌉₊
  have hK : x + y ≤ K := Nat.le_ceil _
  have hs0 : 0 < x + y := by linarith
  have hterm : ∀ n ∈ Finset.range K,
      2 * y / (16 * (x + y) ^ 4) * ((n : ℝ) + 1) ≤ a n := by
    intro n hn
    have hn' : (n : ℝ) < x + y := Nat.lt_ceil.mp (Finset.mem_range.mp hn)
    have hxn : 0 < x + n := by positivity
    have h1 : (x + n) ^ 2 + y ^ 2 ≤ 4 * (x + y) ^ 2 := by nlinarith
    have h2 : ((x + n) ^ 2 + y ^ 2) ^ 2 ≤ 16 * (x + y) ^ 4 := by
      have h0 : 0 ≤ (x + n) ^ 2 + y ^ 2 := by positivity
      nlinarith
    have h3 : 2 * y * ((n : ℝ) + 1) ≤ 2 * (x + n) * y := by nlinarith
    calc 2 * y / (16 * (x + y) ^ 4) * ((n : ℝ) + 1) = 2 * y * ((n : ℝ) + 1) / (16 * (x + y) ^ 4) := by
          ring
      _ ≤ 2 * (x + n) * y / ((x + n) ^ 2 + y ^ 2) ^ 2 :=
          div_le_div₀ (by positivity) h3 (by positivity) h2
  have hsum := hS.summable.sum_le_tsum (Finset.range K) (fun n _ => ha0 n)
  refine le_trans ?_ (le_trans (Finset.sum_le_sum hterm) hsum)
  rw [← Finset.mul_sum, sum_range_succ_cast]
  have e : y / (16 * (x + y) ^ 2) = 2 * y / (16 * (x + y) ^ 4) * ((x + y) ^ 2 / 2) := by
    field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : (x + y) ^ 2 ≤ (K : ℝ) * (K + 1) := by nlinarith
  linarith

theorem digamma_re_sub_log_le {z : ℂ} {x0 : ℝ} (hx0 : 0 < x0) (hz : x0 ≤ z.re) :
    |(Complex.digamma z).re - Real.log ‖z‖| ≤ ∑' n : ℕ, ((x0 + n) ^ 2)⁻¹ := by
  set B := ∑' n : ℕ, ((x0 + n) ^ 2)⁻¹
  set x := z.re with hxdef
  set y := z.im
  have hzxy : z = (x : ℂ) + y * Complex.I := (Complex.re_add_im z).symm
  have hmem : ∀ t : ℝ, 0 < t → ((t : ℂ) + y * Complex.I) ∈ Complex.slitPlane := fun t ht =>
    mem_slitPlane_of_re_pos (by simpa using ht)
  set h : ℝ → ℝ := fun t => Real.log ‖Complex.Gamma ((t : ℂ) + y * Complex.I)‖
  have hh : ∀ t : ℝ, 0 < t → HasDerivAt h (Complex.digamma ((t : ℂ) + y * Complex.I)).re t := by
    intro t0 ht0
    set w0 : ℂ := (t0 : ℂ) + y * Complex.I
    have hw0 := hmem t0 ht0
    set c := Complex.Gamma w0
    have hc : c ≠ 0 := Complex.Gamma_ne_zero (slitPlane_ne_neg_nat hw0)
    have hf : HasDerivAt (fun t : ℝ => Complex.Gamma ((t : ℂ) + y * Complex.I))
        (Complex.digamma w0 * c) t0 := by
      have h1 := (Gamma_hasDerivAt_digamma hw0).comp (t0 : ℂ)
        ((hasDerivAt_id (t0 : ℂ)).add_const (y * Complex.I))
      simpa using h1.comp_ofReal
    have hgc : Complex.Gamma ((t0 : ℂ) + y * Complex.I) = c := rfl
    have hg := (hf.div_const c).clog_real
      (by rw [hgc, div_self hc]; exact Complex.one_mem_slitPlane)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t0 hg
    have hre' : HasDerivAt (fun t : ℝ => (Complex.log (Complex.Gamma ((t : ℂ) + y * Complex.I) / c)).re
        + Real.log ‖c‖) (Complex.digamma w0).re t0 := by
      have := hre.add_const (Real.log ‖c‖)
      convert this using 1
      · rfl
      rw [Complex.reCLM_apply, hgc, div_self hc, div_one, mul_div_assoc, div_self hc, mul_one]
    refine hre'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht0] with t ht
    have hne : Complex.Gamma ((t : ℂ) + y * Complex.I) ≠ 0 :=
      Complex.Gamma_ne_zero (slitPlane_ne_neg_nat (hmem t ht))
    simp only [h]
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hne) (norm_ne_zero_iff.mpr hc)]
    ring
  have hxpos : 0 < x := lt_of_lt_of_le hx0 hz
  have hrec : h (x + 1) - h x = Real.log ‖z‖ := by
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hxdef
      linarith
    have hG : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (slitPlane_ne_neg_nat (mem_slitPlane_of_re_pos hxpos))
    simp only [h]
    have e : ((x + 1 : ℝ) : ℂ) + y * Complex.I = z + 1 := by rw [hzxy]; push_cast; ring
    rw [e, ← hzxy, Complex.Gamma_add_one z hz0, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hz0) (norm_ne_zero_iff.mpr hG)]
    ring
  obtain ⟨ξ, hξ, hξd⟩ := exists_hasDerivAt_eq_slope h
    (fun t => (Complex.digamma ((t : ℂ) + y * Complex.I)).re) (by linarith : x < x + 1)
    (fun t ht => (hh t (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hh t (by linarith [ht.1]))
  rw [hrec, show x + 1 - x = 1 by ring, div_one] at hξd
  rw [← hξd]
  set φ : ℝ → ℂ := fun t => Complex.digamma ((t : ℂ) + y * Complex.I)
  have hφ : ∀ t ∈ Icc x ξ, HasDerivWithinAt φ (trigammaSeries ((t : ℂ) + y * Complex.I)) (Icc x ξ) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 := (hasDerivAt_digamma (hmem t ht0)).comp (t : ℂ)
      ((hasDerivAt_id (t : ℂ)).add_const (y * Complex.I))
    have h2 := h1.comp_ofReal
    simp only [mul_one] at h2
    exact h2.hasDerivWithinAt
  have hbd : ∀ t ∈ Ico x ξ, ‖trigammaSeries ((t : ℂ) + y * Complex.I)‖ ≤ B := by
    intro t ht
    exact trigammaSeries_norm_le hx0 (by simp; linarith [ht.1])
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hφ hbd ξ ⟨hξ.1.le, le_rfl⟩
  have hB : 0 ≤ B := tsum_nonneg (fun n => by positivity)
  have hφx : φ x = Complex.digamma z := by simp only [φ]; rw [← hzxy]
  rw [hφx] at hmv
  have h1 : |(φ ξ).re - (Complex.digamma z).re| ≤ ‖φ ξ - Complex.digamma z‖ := by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  rw [abs_sub_comm]
  calc |(φ ξ).re - (Complex.digamma z).re| ≤ B * (ξ - x) := h1.trans hmv
    _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith [hξ.2]) hB
    _ = B := mul_one B

end Selberg

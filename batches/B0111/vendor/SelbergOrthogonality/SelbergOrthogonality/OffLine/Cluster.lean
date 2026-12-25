module

public import Mathlib.Analysis.Complex.CanonicalDecomposition
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.Hadamard
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.AbsMax
public import SelbergOrthogonality.DensityUpper.ZeroDisc

@[expose] public section

noncomputable section

open Metric Set Filter Complex
open scoped ComplexConjugate

namespace Selberg

theorem canonicalFactor_norm_identity (R : ℝ) (u z : ℂ) :
    ‖(R:ℂ)^2 - conj u * z‖^2 - (R * ‖z - u‖)^2 = (R^2 - ‖z‖^2) * (R^2 - ‖u‖^2) := by
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, pow_two]
  ring

theorem one_le_norm_canonicalFactor {R : ℝ} (hR : 0 < R) {u z : ℂ} (hu : ‖u‖ < R)
    (hz : ‖z‖ ≤ R) (hzu : z ≠ u) : 1 ≤ ‖canonicalFactor R u z‖ := by
  rw [canonicalFactor_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR, one_le_div (by have := norm_pos_iff.mpr (sub_ne_zero.mpr hzu); positivity)]
  have hid := canonicalFactor_norm_identity R u z
  have h1 : 0 ≤ (R^2 - ‖z‖^2) * (R^2 - ‖u‖^2) := by
    apply mul_nonneg <;> nlinarith [norm_nonneg z, norm_nonneg u]
  have h2 : (R * ‖z - u‖)^2 ≤ ‖(R:ℂ)^2 - conj u * z‖^2 := by linarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2

theorem norm_canonicalFactor_le {R ρ : ℝ} (hR : 1 ≤ R) (hρ₀ : 0 ≤ ρ) (hρ : ρ < 1) {u z : ℂ}
    (hu : 1 ≤ ‖u‖) (hz : ‖z‖ ≤ ρ) : ‖canonicalFactor R u z‖ ≤ (R + ρ) / (1 - ρ) := by
  have hR0 : 0 < R := by linarith
  have hzu : 0 < ‖z - u‖ := by
    have := norm_sub_norm_le u z
    rw [norm_sub_rev] at this
    linarith
  have hlow : 1 - ρ ≤ ‖z - u‖ := by
    have := norm_sub_norm_le u z
    rw [norm_sub_rev] at this
    linarith
  rw [canonicalFactor_apply, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR0, div_le_div_iff₀ (by positivity) (by linarith)]
  have hnum : ‖(R:ℂ)^2 - conj u * z‖ ≤ R^2 + ‖u‖ * ρ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0, norm_mul,
      Complex.norm_conj]
    gcongr
  have hzu' : ‖u‖ - ρ ≤ ‖z - u‖ := by
    have := norm_sub_norm_le u z
    rw [norm_sub_rev] at this
    linarith
  have hkey : (R^2 + ‖u‖ * ρ) * (1 - ρ) ≤ (R + ρ) * (R * (‖u‖ - ρ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hu), mul_nonneg hρ₀
      (sub_nonneg.mpr hR), mul_nonneg (mul_nonneg hρ₀ (sub_nonneg.mpr hR)) (sub_nonneg.mpr hu),
      mul_nonneg (mul_nonneg hρ₀ hρ₀) (sub_nonneg.mpr hR), mul_nonneg hρ₀ (sub_nonneg.mpr hρ.le)]
  calc ‖(R:ℂ)^2 - conj u * z‖ * (1 - ρ) ≤ (R^2 + ‖u‖ * ρ) * (1 - ρ) :=
        mul_le_mul_of_nonneg_right hnum (by linarith)
    _ ≤ (R + ρ) * (R * (‖u‖ - ρ)) := hkey
    _ ≤ (R + ρ) * (R * ‖z - u‖) := by gcongr

theorem exists_log_of_ne_zero {R : ℝ} {h : ℂ → ℂ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ h (ball 0 R)) (hz : ∀ z ∈ ball (0:ℂ) R, h z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 R) ∧ (∀ z ∈ ball (0:ℂ) R, exp (L z) = h z) ∧
      |(L 0).im| ≤ Real.pi := by
  have h0 : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR
  have hk : DifferentiableOn ℂ (fun z => deriv h z / h z) (ball 0 R) :=
    (hd.deriv isOpen_ball).div hd hz
  obtain ⟨P, hP⟩ := hk.isExactOn_ball
  let L := fun z => P z - P 0 + Complex.log (h 0)
  have hL (z : ℂ) (hz' : z ∈ ball (0:ℂ) R) : HasDerivAt L (deriv h z / h z) z := by
    have := ((hP z hz').sub_const (P 0)).add_const (Complex.log (h 0))
    exact this
  have hLd : DifferentiableOn ℂ L (ball 0 R) := fun z hz' => (hL z hz').differentiableAt.differentiableWithinAt
  refine ⟨L, hLd, ?_, ?_⟩
  · let q := fun z => h z * exp (-L z)
    have hq (z : ℂ) (hz' : z ∈ ball (0:ℂ) R) : HasDerivAt q 0 z := by
      have hh : HasDerivAt h (deriv h z) z :=
        (hd.differentiableAt (isOpen_ball.mem_nhds hz')).hasDerivAt
      have he := ((hL z hz').neg).cexp
      convert hh.mul he using 1
      field_simp [hz z hz']
      ring
    have hqd : DifferentiableOn ℂ q (ball 0 R) := fun z hz' =>
      (hq z hz').differentiableAt.differentiableWithinAt
    have hconst := fun z (hz' : z ∈ ball (0:ℂ) R) => isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0:ℂ) R).isPreconnected hqd (fun w hw => (hq w hw).deriv) hz' h0
    intro z hz'
    have h1 := hconst z hz'
    have hq0 : q 0 = 1 := by
      simp only [q, L, sub_self, zero_add]
      rw [Complex.exp_neg, Complex.exp_log (hz 0 h0), mul_inv_cancel₀ (hz 0 h0)]
    rw [hq0] at h1
    simp only [q] at h1
    rw [Complex.exp_neg] at h1
    have hne : exp (L z) ≠ 0 := Complex.exp_ne_zero _
    field_simp at h1
    exact h1.symm
  · simp only [L, sub_self, zero_add]
    rw [Complex.log_im]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

theorem three_circles {L : ℂ → ℂ} {R a b : ℝ} (ha : 0 < a) (hab : a < b) (hbR : b < R)
    (hL : DifferentiableOn ℂ L (ball 0 R)) {M₀ M₂ : ℝ}
    (h₀ : ∀ z ∈ sphere (0:ℂ) a, ‖L z‖ ≤ M₀) (h₂ : ∀ z ∈ sphere (0:ℂ) b, ‖L z‖ ≤ M₂)
    {z₀ : ℂ} (hz₁ : a ≤ ‖z₀‖) (hz₂ : ‖z₀‖ ≤ b) :
    ‖L z₀‖ ≤ M₀ ^ (1 - (Real.log ‖z₀‖ - Real.log a) / (Real.log b - Real.log a)) *
      M₂ ^ ((Real.log ‖z₀‖ - Real.log a) / (Real.log b - Real.log a)) := by
  open Complex.HadamardThreeLines in
  have hb : 0 < b := ha.trans hab
  have hz0 : z₀ ≠ 0 := norm_pos_iff.mp (ha.trans_le hz₁)
  let φ := fun w : ℂ => L (exp w)
  have hlu : Real.log a < Real.log b := Real.log_lt_log ha hab
  have hexp (w : ℂ) (hw : w ∈ verticalClosedStrip (Real.log a) (Real.log b)) :
      exp w ∈ closedBall (0:ℂ) b := by
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    calc Real.exp w.re ≤ Real.exp (Real.log b) := Real.exp_le_exp.mpr hw.2
      _ = b := Real.exp_log hb
  have hdiff : DifferentiableOn ℂ φ (verticalClosedStrip (Real.log a) (Real.log b)) := by
    intro w hw
    have h1 : exp w ∈ ball (0:ℂ) R := closedBall_subset_ball hbR (hexp w hw)
    exact ((hL.differentiableAt (isOpen_ball.mem_nhds h1)).comp w
      (Complex.differentiableAt_exp)).differentiableWithinAt
  have hcl : closure (verticalStrip (Real.log a) (Real.log b)) ⊆
      verticalClosedStrip (Real.log a) (Real.log b) :=
    closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0:ℂ) b).exists_bound_of_continuousOn
    (hL.continuousOn.mono (closedBall_subset_ball hbR))
  have hB : BddAbove ((norm ∘ φ) '' verticalClosedStrip (Real.log a) (Real.log b)) := by
    refine ⟨K, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hK _ (hexp w hw)
  have hl : ∀ z ∈ re ⁻¹' {Real.log a}, ‖φ z‖ ≤ M₀ := by
    intro z hz
    apply h₀
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp, show z.re = Real.log a from hz,
      Real.exp_log ha]
  have hu : ∀ z ∈ re ⁻¹' {Real.log b}, ‖φ z‖ ≤ M₂ := by
    intro z hz
    apply h₂
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp, show z.re = Real.log b from hz,
      Real.exp_log hb]
  have hw₀ : Complex.log z₀ ∈ verticalClosedStrip (Real.log a) (Real.log b) := by
    change (Complex.log z₀).re ∈ Icc _ _
    rw [Complex.log_re]
    exact ⟨Real.log_le_log ha hz₁, Real.log_le_log (ha.trans_le hz₁) hz₂⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip' hlu hw₀
    ((hdiff.mono hcl).diffContOnCl) hB hl hu
  simp only [φ, Complex.exp_log hz0, Complex.log_re] at h
  exact h

theorem entire_analyticOrder_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₁ : ℂ}
    (h1 : f z₁ ≠ 0) (z : ℂ) : analyticOrderAt f z ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := univ)
    (fun w _ => hf.analyticAt w) isPreconnected_univ (mem_univ z₁) (mem_univ z)
    (by rw [analyticOrderAt_eq_zero.mpr (Or.inr h1)]; exact ENat.zero_ne_top)

theorem entire_order_ne_top {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₁ : ℂ} (h1 : f z₁ ≠ 0)
    (z : ℂ) : meromorphicOrderAt f z ≠ ⊤ := by
  have h := entire_analyticOrder_ne_top hf h1 z
  rw [(hf.analyticAt z).meromorphicOrderAt_eq]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h
  rw [← hn]
  simp

theorem entire_order_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (h : f z ≠ 0) :
    meromorphicOrderAt f z = 0 := by
  rw [(hf.analyticAt z).meromorphicOrderAt_eq, analyticOrderAt_eq_zero.mpr (Or.inr h)]
  simp

theorem divisor_nonneg_of_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (U : Set ℂ) (i : ℂ) :
    0 ≤ MeromorphicOn.divisor f U i := by
  by_cases hi : i ∈ U
  · rw [divisor_eq_orderNat (fun z _ => hf.analyticAt z) hi]
    positivity
  · rw [MeromorphicOn.divisor_def]
    split_ifs with h'
    · exact absurd h'.2 hi
    · exact le_rfl

theorem orderNat_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₁ : ℂ} (h1 : f z₁ ≠ 0)
    {u : ℂ} (hfu : f u = 0) : analyticOrderNatAt f u ≠ 0 := by
  intro h0
  rcases ENat.toNat_eq_zero.mp h0 with h' | h'
  · exact (analyticOrderAt_ne_zero.mpr ⟨hf.analyticAt u, hfu⟩) h'
  · exact entire_analyticOrder_ne_top hf h1 u h'

theorem divisor_ne_zero_of_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₁ : ℂ} (h1 : f z₁ ≠ 0)
    {U : Set ℂ} {u : ℂ} (hu : u ∈ U) (hfu : f u = 0) : MeromorphicOn.divisor f U u ≠ 0 := by
  rw [divisor_eq_orderNat (fun z _ => hf.analyticAt z) hu]
  exact_mod_cast orderNat_ne_zero hf h1 hfu

theorem zero_of_divisor_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) {U : Set ℂ} {u : ℂ}
    (hu : MeromorphicOn.divisor f U u ≠ 0) : u ∈ U ∧ f u = 0 := by
  have hiU : u ∈ U := (MeromorphicOn.divisor f U).supportWithinDomain hu
  refine ⟨hiU, ?_⟩
  by_contra hfi
  apply hu
  rw [MeromorphicOn.divisor_apply (fun z _ => (hf.analyticAt z).meromorphicAt) hiU,
    entire_order_zero hf hfi]
  simp

theorem exists_radius_avoid {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₁ : ℂ} (h1 : f z₁ ≠ 0)
    {p q : ℝ} (hpq : p < q) : ∃ R ∈ Ioo p q, ∀ z ∈ sphere (0:ℂ) R, f z ≠ 0 := by
  have hfin : (Function.support (MeromorphicOn.divisor f (closedBall (0:ℂ) q))).Finite :=
    (MeromorphicOn.divisor f (closedBall (0:ℂ) q)).finiteSupport (isCompact_closedBall 0 q)
  obtain ⟨R, hR, hRn⟩ :=
    (Set.Ioo_infinite hpq).exists_notMem_finite (hfin.image (fun z : ℂ => ‖z‖))
  refine ⟨R, hR, fun z hz hfz => hRn ⟨z, ?_, mem_sphere_zero_iff_norm.mp hz⟩⟩
  have hzq : z ∈ closedBall (0:ℂ) q := by
    rw [mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.mp hz]; exact hR.2.le
  exact divisor_ne_zero_of_zero hf h1 hzq hfz

theorem interp_contra {θ lam ν β X Y L : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hlam : 0 < lam)
    (hβ : 1 ≤ β) (hν : 0 ≤ ν) (hνdef : ν ≤ (lam / (2 * β)) ^ (1 / (1 - θ))) (hL : 0 < L)
    (hX0 : 0 ≤ X) (hX : X ≤ ν * L) (hY0 : 0 ≤ Y) (hY : Y ≤ β * L)
    (h : lam * L ≤ X ^ (1 - θ) * Y ^ θ) : False := by
  have h1θ : 0 < 1 - θ := by linarith
  have hq : 0 ≤ lam / (2 * β) := by positivity
  have hXb : X ^ (1 - θ) ≤ lam / (2 * β) * L ^ (1 - θ) := by
    calc X ^ (1 - θ) ≤ (ν * L) ^ (1 - θ) := Real.rpow_le_rpow hX0 hX h1θ.le
      _ = ν ^ (1 - θ) * L ^ (1 - θ) := Real.mul_rpow hν hL.le
      _ ≤ ((lam / (2 * β)) ^ (1 / (1 - θ))) ^ (1 - θ) * L ^ (1 - θ) := by
        gcongr
      _ = lam / (2 * β) * L ^ (1 - θ) := by
        rw [← Real.rpow_mul hq, one_div_mul_cancel h1θ.ne', Real.rpow_one]
  have hYb : Y ^ θ ≤ β * L ^ θ := by
    calc Y ^ θ ≤ (β * L) ^ θ := Real.rpow_le_rpow hY0 hY hθ0
      _ = β ^ θ * L ^ θ := Real.mul_rpow (by positivity) hL.le
      _ ≤ β * L ^ θ := by
        gcongr
        calc β ^ θ ≤ β ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hβ hθ1.le
          _ = β := Real.rpow_one β
  have hLL : L ^ (1 - θ) * L ^ θ = L := by
    rw [← Real.rpow_add hL, sub_add_cancel, Real.rpow_one]
  have hβ0 : β ≠ 0 := by positivity
  have hb : X ^ (1 - θ) * Y ^ θ ≤ lam / 2 * L := by
    calc X ^ (1 - θ) * Y ^ θ ≤ (lam / (2 * β) * L ^ (1 - θ)) * (β * L ^ θ) :=
          mul_le_mul hXb hYb (by positivity) (by positivity)
      _ = lam / 2 * L := by
        rw [show lam / (2 * β) * L ^ (1 - θ) * (β * L ^ θ) =
          lam / (2 * β) * β * (L ^ (1 - θ) * L ^ θ) by ring, hLL]
        field_simp
  nlinarith

theorem decomp_log_norm {f h : ℂ → ℂ} {R : ℝ} (hR : 0 < R) (hf : Differentiable ℂ f)
    (D : ECanonicalDecomp f h R) (hsph : ∀ z ∈ sphere (0:ℂ) R, f z ≠ 0)
    {w : ℂ} (hw : w ∈ closedBall (0:ℂ) R) (hfw : f w ≠ 0) :
    Real.log ‖h w‖ = (∑ᶠ i, (MeromorphicOn.divisor f (ball 0 R) i : ℝ) *
      Real.log ‖canonicalFactor R i w‖) + Real.log ‖f w‖ := by
  have h0 := D.log_norm_eq hw (entire_order_zero hf hfw) hR
  have hS : ∀ i, MeromorphicOn.divisor f (sphere 0 R) i = 0 := by
    intro i
    rw [MeromorphicOn.divisor_def]
    split_ifs with hi
    · rw [entire_order_zero hf (hsph i hi.2)]
      simp
    · rfl
  rw [(hf.analyticAt w).meromorphicTrailingCoeffAt_of_ne_zero hfw] at h0
  simp only [hS, Int.cast_zero, zero_mul, finsum_zero, sub_zero] at h0
  exact h0

theorem cluster_log_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R r K A : ℝ}
    (hR : 1 < R) (hr₁ : 1 / 2 < r) (hr : r < R) (hK : 0 ≤ K) (hA : 0 < A)
    (hsph : ∀ z ∈ sphere (0:ℂ) R, f z ≠ 0)
    (hzero : ∀ z ∈ ball (0:ℂ) R, f z = 0 → 1 ≤ ‖z‖)
    (hbig : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ Real.exp A)
    (hsmall : ∀ z ∈ ball (0:ℂ) (3 / 4), ‖f z‖ ≤ Real.exp K)
    (h0 : Real.exp (-K) ≤ ‖f 0‖)
    {z₀ : ℂ} (hz₁ : 1 / 2 ≤ ‖z₀‖) (hz₂ : ‖z₀‖ ≤ r) (hfz : f z₀ ≠ 0) :
    Real.log ‖f z₀‖ ≤
      (9 * (K + ((∑ᶠ u, MeromorphicOn.divisor f (ball 0 R) u : ℤ) : ℝ) *
          Real.log (4 * R + 3) + Real.pi + 1)) ^
        (1 - (Real.log ‖z₀‖ - Real.log (1 / 2)) / (Real.log r - Real.log (1 / 2))) *
      ((2 * A * r + (K + ((∑ᶠ u, MeromorphicOn.divisor f (ball 0 R) u : ℤ) : ℝ) *
          Real.log (4 * R + 3) + Real.pi) * (R + r)) / (R - r)) ^
        ((Real.log ‖z₀‖ - Real.log (1 / 2)) / (Real.log r - Real.log (1 / 2))) := by
  have hR0 : 0 < R := by linarith
  have hf0 : f 0 ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le h0)
  have hmer : MeromorphicOn f (closedBall 0 R) := fun z _ => (hf.analyticAt z).meromorphicAt
  obtain ⟨h, D⟩ := hmer.exists_ecanonicalDecomp (fun u => entire_order_ne_top hf hf0 u)
  set Dv := MeromorphicOn.divisor f (ball (0:ℂ) R) with hDv
  set m : ℝ := ((∑ᶠ u, Dv u : ℤ) : ℝ) with hm
  set N : ℝ := K + m * Real.log (4 * R + 3) with hN
  have hfin : (Function.support Dv).Finite := hmer.divisor_ball_support_finite
  set s := hfin.toFinset
  have hsupp : Function.support Dv ⊆ ↑s := by simp [s]
  have hDnn : ∀ i, 0 ≤ Dv i := by
    intro i
    by_cases hi : i ∈ ball (0:ℂ) R
    · rw [hDv, divisor_eq_orderNat (fun z _ => hf.analyticAt z) hi]
      positivity
    · rw [hDv, MeromorphicOn.divisor_def]
      split_ifs with h'
      · exact absurd h'.2 hi
      · exact le_rfl
  have hDz : ∀ i, Dv i ≠ 0 → i ∈ ball (0:ℂ) R ∧ f i = 0 := by
    intro i hi
    have hib : i ∈ ball (0:ℂ) R := Dv.supportWithinDomain hi
    refine ⟨hib, ?_⟩
    by_contra hfi
    apply hi
    rw [hDv, MeromorphicOn.divisor_apply (hmer.mono_set ball_subset_closedBall) hib,
      entire_order_zero hf hfi]
    simp
  have hm_eq : m = ∑ i ∈ s, (Dv i : ℝ) := by
    rw [hm, finsum_eq_sum_of_support_subset _ hsupp]
    push_cast
    rfl
  have hm0 : 0 ≤ m := by rw [hm_eq]; exact Finset.sum_nonneg fun i _ => by exact_mod_cast hDnn i
  have hlog43 : 0 ≤ Real.log (4 * R + 3) := Real.log_nonneg (by linarith)
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hS_supp (w : ℂ) : Function.support (fun i => (Dv i : ℝ) * Real.log ‖canonicalFactor R i w‖)
      ⊆ ↑s := by
    intro i hi
    apply hsupp
    intro h'
    apply hi
    simp [h']
  have hS_nn : ∀ w ∈ closedBall (0:ℂ) R, f w ≠ 0 →
      0 ≤ ∑ᶠ i, (Dv i : ℝ) * Real.log ‖canonicalFactor R i w‖ := by
    intro w hw hfw
    apply finsum_nonneg
    intro i
    by_cases hi : Dv i = 0
    · simp [hi]
    obtain ⟨hib, hfi⟩ := hDz i hi
    have hwi : w ≠ i := fun h' => hfw (h' ▸ hfi)
    have h1 := one_le_norm_canonicalFactor hR0 (mem_ball_zero_iff.mp hib)
      (mem_closedBall_zero_iff.mp hw) hwi
    exact mul_nonneg (by exact_mod_cast hDnn i) (Real.log_nonneg h1)
  have hS_le : ∀ w : ℂ, ‖w‖ ≤ 3 / 4 →
      ∑ᶠ i, (Dv i : ℝ) * Real.log ‖canonicalFactor R i w‖ ≤ m * Real.log (4 * R + 3) := by
    intro w hw
    rw [finsum_eq_sum_of_support_subset _ (hS_supp w), hm_eq, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : Dv i = 0
    · simp [hi]
    obtain ⟨hib, hfi⟩ := hDz i hi
    have hi1 : 1 ≤ ‖i‖ := hzero i hib hfi
    have hwi : w ≠ i := by
      intro h'
      rw [h'] at hw
      linarith
    have h1 := one_le_norm_canonicalFactor hR0 (mem_ball_zero_iff.mp hib)
      (by linarith) hwi
    have h2 := norm_canonicalFactor_le hR.le (by norm_num : (0:ℝ) ≤ 3 / 4) (by norm_num) hi1 hw
    have h3 : (R + 3 / 4) / (1 - 3 / 4) = 4 * R + 3 := by ring
    rw [h3] at h2
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h2) (by exact_mod_cast hDnn i)
  have hS_sph : ∀ w ∈ sphere (0:ℂ) R, ∑ᶠ i, (Dv i : ℝ) * Real.log ‖canonicalFactor R i w‖ = 0 := by
    intro w hw
    apply finsum_eq_zero_of_forall_eq_zero
    intro i
    by_cases hi : Dv i = 0
    · simp [hi]
    obtain ⟨hib, _⟩ := hDz i hi
    rw [norm_canonicalFactor_eval_circle_eq_one hib hw, Real.log_one, mul_zero]
  have hlogh : ∀ w ∈ closedBall (0:ℂ) R, f w ≠ 0 → Real.log ‖h w‖ =
      (∑ᶠ i, (Dv i : ℝ) * Real.log ‖canonicalFactor R i w‖) + Real.log ‖f w‖ :=
    fun w hw hfw => decomp_log_norm hR0 hf D hsph hw hfw
  have hhd : DifferentiableOn ℂ h (closedBall 0 R) := fun z hz =>
    (D.analyticOnNhd z hz).differentiableAt.differentiableWithinAt
  have hmax : ∀ z ∈ closedBall (0:ℂ) R, ‖h z‖ ≤ Real.exp A := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    · apply DifferentiableOn.diffContOnCl
      rwa [closure_ball _ hR0.ne']
    · intro w hw
      rw [frontier_ball _ hR0.ne'] at hw
      have hwc : w ∈ closedBall (0:ℂ) R := sphere_subset_closedBall hw
      have e := hlogh w hwc (hsph w hw)
      rw [hS_sph w hw, zero_add] at e
      have hh0 : 0 < ‖h w‖ := norm_pos_iff.mpr (D.ne_zero w hwc)
      have hf0' : 0 < ‖f w‖ := norm_pos_iff.mpr (hsph w hw)
      rw [Real.log_injOn_pos hh0 hf0' e]
      exact hbig w hw
    · rwa [closure_ball _ hR0.ne']
  obtain ⟨L, hLd, hLexp, hLim⟩ := exists_log_of_ne_zero hR0 (hhd.mono ball_subset_closedBall)
    (fun z hz => D.ne_zero z (ball_subset_closedBall hz))
  have hLre : ∀ z ∈ ball (0:ℂ) R, (L z).re = Real.log ‖h z‖ := by
    intro z hz
    rw [← hLexp z hz, Complex.norm_exp, Real.log_exp]
  have hLA : MapsTo L (ball 0 R) {z | z.re ≤ A} := by
    intro z hz
    change (L z).re ≤ A
    rw [hLre z hz, ← Real.log_exp A]
    exact Real.log_le_log (norm_pos_iff.mpr (D.ne_zero z (ball_subset_closedBall hz)))
      (hmax z (ball_subset_closedBall hz))
  have h0b : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self hR0
  have hL0 : ‖L 0‖ ≤ N + Real.pi := by
    have e := hlogh 0 (ball_subset_closedBall h0b) hf0
    have hs0 := hS_nn 0 (ball_subset_closedBall h0b) hf0
    have hs1 := hS_le 0 (by norm_num)
    have hf1 : Real.log ‖f 0‖ ≤ K := by
      rw [← Real.log_exp K]
      exact Real.log_le_log (norm_pos_iff.mpr hf0) (hsmall 0 (by simp))
    have hf2 : -K ≤ Real.log ‖f 0‖ := by
      rw [← Real.log_exp (-K)]
      exact Real.log_le_log (Real.exp_pos _) h0
    have hre : |(L 0).re| ≤ N := by
      rw [hLre 0 h0b, e, abs_le, hN]
      constructor <;> linarith
    calc ‖L 0‖ ≤ |(L 0).re| + |(L 0).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ N + Real.pi := add_le_add hre hLim
  have hball34 : ball (0:ℂ) (3 / 4) ⊆ ball (0:ℂ) R := ball_subset_ball (by linarith)
  have hLN : MapsTo L (ball 0 (3 / 4)) {z | z.re ≤ N + 1} := by
    intro z hz
    change (L z).re ≤ N + 1
    have hz' := mem_ball_zero_iff.mp hz
    have hfz' : f z ≠ 0 := by
      intro h'
      have := hzero z (hball34 hz) h'
      linarith
    rw [hLre z (hball34 hz), hlogh z (ball_subset_closedBall (hball34 hz)) hfz']
    have hs1 := hS_le z hz'.le
    have hf1 : Real.log ‖f z‖ ≤ K := by
      rw [← Real.log_exp K]
      exact Real.log_le_log (norm_pos_iff.mpr hfz') (hsmall z hz)
    rw [hN]
    linarith
  have hM₀ : ∀ z ∈ sphere (0:ℂ) (1 / 2), ‖L z‖ ≤ 9 * (N + Real.pi + 1) := by
    intro z hz
    have hz' : ‖z‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hz
    have hzb : z ∈ ball (0:ℂ) (3 / 4) := by rw [mem_ball_zero_iff, hz']; norm_num
    have hbc := Complex.borelCaratheodory (by positivity : (0:ℝ) < N + 1)
      (hLd.mono hball34) hLN (by norm_num) hzb
    rw [hz'] at hbc
    have hpi := Real.pi_pos
    calc ‖L z‖ ≤ 2 * (N + 1) * (1 / 2) / (3 / 4 - 1 / 2) +
          ‖L 0‖ * (3 / 4 + 1 / 2) / (3 / 4 - 1 / 2) := hbc
      _ = 4 * (N + 1) + 5 * ‖L 0‖ := by ring
      _ ≤ 9 * (N + Real.pi + 1) := by nlinarith
  have hM₂ : ∀ z ∈ sphere (0:ℂ) r, ‖L z‖ ≤ (2 * A * r + (N + Real.pi) * (R + r)) / (R - r) := by
    intro z hz
    have hz' : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hzb : z ∈ ball (0:ℂ) R := by rw [mem_ball_zero_iff, hz']; exact hr
    have hbc := Complex.borelCaratheodory hA hLd hLA hR0 hzb
    rw [hz'] at hbc
    have hRr : 0 < R - r := by linarith
    calc ‖L z‖ ≤ 2 * A * r / (R - r) + ‖L 0‖ * (R + r) / (R - r) := hbc
      _ = (2 * A * r + ‖L 0‖ * (R + r)) / (R - r) := by ring
      _ ≤ (2 * A * r + (N + Real.pi) * (R + r)) / (R - r) := by
        gcongr
  have h3c := three_circles (by norm_num : (0:ℝ) < 1 / 2) hr₁ hr hLd hM₀ hM₂ hz₁ hz₂
  have hz₀b : z₀ ∈ ball (0:ℂ) R := by rw [mem_ball_zero_iff]; linarith
  have e := hlogh z₀ (ball_subset_closedBall hz₀b) hfz
  have hs0 := hS_nn z₀ (ball_subset_closedBall hz₀b) hfz
  calc Real.log ‖f z₀‖ ≤ Real.log ‖h z₀‖ := by rw [e]; linarith
    _ = (L z₀).re := (hLre z₀ hz₀b).symm
    _ ≤ ‖L z₀‖ := Complex.re_le_norm _
    _ ≤ _ := h3c

theorem cluster_final {K m R r₂ A' C' L η lam θ β δ : ℝ} (hK : 0 ≤ K) (hm0 : 0 ≤ m)
    (hR1 : 1 < R) (hR2 : R ≤ 2) (hr₂0 : 0 < r₂) (hRr : δ ≤ R - r₂) (hδ : 0 < δ) (hA' : 0 < A')
    (hA'L : A' ≤ C' * L) (hC' : 0 ≤ C') (hL : 0 < L) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηL : K + Real.pi + 1 ≤ η * L) (hm : m < η * L) (hβdef : β = (4 * C' + 44) / δ + 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hlam : 0 < lam)
    (hην : 99 * η ≤ (lam / (2 * β)) ^ (1 / (1 - θ)))
    (hcl : lam * L ≤ (9 * (K + m * Real.log (4 * R + 3) + Real.pi + 1)) ^ (1 - θ) *
      ((2 * A' * r₂ + (K + m * Real.log (4 * R + 3) + Real.pi) * (R + r₂)) / (R - r₂)) ^ θ) :
    False := by
  have hβ : 1 ≤ β := by
    rw [hβdef]
    have : 0 ≤ (4 * C' + 44) / δ := by positivity
    linarith
  have hlog43 : Real.log (4 * R + 3) ≤ 10 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 * R + 3 by linarith)
    linarith
  have hlog43' : 0 ≤ Real.log (4 * R + 3) := Real.log_nonneg (by linarith)
  have hmlog : m * Real.log (4 * R + 3) ≤ 10 * (η * L) := by
    calc m * Real.log (4 * R + 3) ≤ (η * L) * 10 :=
          mul_le_mul hm.le hlog43 hlog43' (by positivity)
      _ = 10 * (η * L) := by ring
  have hml0 : 0 ≤ m * Real.log (4 * R + 3) := mul_nonneg hm0 hlog43'
  have hpi := Real.pi_pos
  have hX : 9 * (K + m * Real.log (4 * R + 3) + Real.pi + 1) ≤ 99 * η * L := by linarith
  have hS0 : 0 ≤ K + m * Real.log (4 * R + 3) + Real.pi := by linarith
  have hnum0 : 0 ≤ 2 * A' * r₂ + (K + m * Real.log (4 * R + 3) + Real.pi) * (R + r₂) := by
    positivity
  have hr₂2 : r₂ ≤ 2 := by linarith
  have e1 : 2 * A' * r₂ ≤ 4 * (C' * L) := by
    have : 2 * A' * r₂ ≤ 2 * A' * 2 := by gcongr
    linarith
  have e2 : K + m * Real.log (4 * R + 3) + Real.pi ≤ 11 * L := by nlinarith
  have e3 : (K + m * Real.log (4 * R + 3) + Real.pi) * (R + r₂) ≤ 11 * L * 4 :=
    mul_le_mul e2 (by linarith) (by linarith) (by positivity)
  have hnum : 2 * A' * r₂ + (K + m * Real.log (4 * R + 3) + Real.pi) * (R + r₂) ≤
      (4 * C' + 44) * L := by linarith
  have hY : (2 * A' * r₂ + (K + m * Real.log (4 * R + 3) + Real.pi) * (R + r₂)) / (R - r₂) ≤
      β * L := by
    calc (2 * A' * r₂ + (K + m * Real.log (4 * R + 3) + Real.pi) * (R + r₂)) / (R - r₂)
        ≤ (2 * A' * r₂ + (K + m * Real.log (4 * R + 3) + Real.pi) * (R + r₂)) / δ :=
          div_le_div_of_nonneg_left hnum0 hδ hRr
      _ ≤ (4 * C' + 44) * L / δ := by gcongr
      _ ≤ β * L := by
        have e : ((4 * C' + 44) / δ + 1) * L = (4 * C' + 44) * L / δ + L := by
          rw [add_mul, one_mul, div_mul_eq_mul_div]
        rw [hβdef, e]
        linarith
  exact interp_contra hθ0 hθ1 hlam hβ (by positivity) hην hL (by positivity) hX
    (div_nonneg hnum0 (by linarith)) hY hcl

private theorem cluster_shift_bounds {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}
    (h : Continuation a A 0 g) (he : GlobalEuler a) {C K K₁ K₂ R t : ℝ}
    (hC : 0 < C) (hR2 : R ≤ 2) (k : ℕ)
    (hup : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 5 → ‖g s‖ ≤ C * (1 + |s.im|) ^ k)
    (hlow : ∀ s : ℂ, 2 ≤ s.re → Real.exp (-K₁) ≤ ‖g s‖)
    (hK₂ : ∀ s : ℂ, 5 / 4 ≤ s.re → ‖g s‖ ≤ K₂)
    (hK₁K : K₁ ≤ K) (hK₂K : Real.log (K₂ + 1) ≤ K) (hK₂0 : 0 ≤ K₂) :
    let f := fun z : ℂ => g (2 + t * I + z)
    (∀ z ∈ ball (0 : ℂ) R, f z = 0 → 1 ≤ ‖z‖) ∧
    (∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ Real.exp (Real.log ((C + 1) * (3 + |t|) ^ k) + 1)) ∧
    (∀ z ∈ ball (0 : ℂ) (3 / 4), ‖f z‖ ≤ Real.exp K) ∧ Real.exp (-K) ≤ ‖f 0‖ := by
  let f := fun z : ℂ => g (2 + t * I + z)
  have hcre : (2 + t * I : ℂ).re = 2 := by simp
  have hcim : (2 + t * I : ℂ).im = t := by simp
  have hzero : ∀ z ∈ ball (0:ℂ) R, f z = 0 → 1 ≤ ‖z‖ := by
    intro z _ hz
    by_contra hlt
    push Not at hlt
    have hre : 1 < (2 + t * I + z).re := by
      rw [Complex.add_re, hcre]
      have h2 := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt hlt)
      linarith [h2.1]
    exact h.ne_zero_right he hre hz
  have hbig : ∀ z ∈ sphere (0:ℂ) R, ‖f z‖ ≤ Real.exp (Real.log ((C + 1) * (3 + |t|) ^ k) + 1) := by
    intro z hz
    have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.mp hz
    have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hzn.le)
    have him := (Complex.abs_im_le_norm z).trans hzn.le
    have h1 : -1 ≤ (2 + t * I + z).re := by rw [Complex.add_re, hcre]; linarith
    have h2 : (2 + t * I + z).re ≤ 5 := by rw [Complex.add_re, hcre]; linarith
    have h3 : 1 + |(2 + t * I + z).im| ≤ 3 + |t| := by
      rw [Complex.add_im, hcim]
      have := abs_add_le t z.im
      linarith
    calc ‖f z‖ = ‖g (2 + t * I + z)‖ := rfl
      _ ≤ C * (1 + |(2 + t * I + z).im|) ^ k := hup _ h1 h2
      _ ≤ (C + 1) * (3 + |t|) ^ k := by
        gcongr
        · linarith
      _ ≤ (C + 1) * (3 + |t|) ^ k * Real.exp 1 := le_mul_of_one_le_right (by positivity)
          (Real.one_le_exp (by norm_num))
      _ = Real.exp (Real.log ((C + 1) * (3 + |t|) ^ k) + 1) := by
        rw [Real.exp_add, Real.exp_log (by positivity)]
  have hsmall : ∀ z ∈ ball (0:ℂ) (3 / 4), ‖f z‖ ≤ Real.exp K := by
    intro z hz
    have hzn := mem_ball_zero_iff.mp hz
    have hre := abs_le.mp ((Complex.abs_re_le_norm z).trans hzn.le)
    have h1 : 5 / 4 ≤ (2 + t * I + z).re := by rw [Complex.add_re, hcre]; linarith
    calc ‖f z‖ ≤ K₂ := hK₂ _ h1
      _ ≤ K₂ + 1 := by linarith
      _ = Real.exp (Real.log (K₂ + 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp K := Real.exp_le_exp.mpr hK₂K
  have h0 : Real.exp (-K) ≤ ‖f 0‖ := by
    calc Real.exp (-K) ≤ Real.exp (-K₁) := Real.exp_le_exp.mpr (neg_le_neg hK₁K)
      _ ≤ ‖g (2 + t * I + 0)‖ := hlow _ (by simp)
  exact ⟨hzero, hbig, hsmall, h0⟩

theorem Continuation.cluster {a : Coeff} {A : Archimedean} {g : ℂ → ℂ}
    (h : Continuation a A 0 g) (ha : a 1 = 1) (hRam : Ramanujan a) (he : GlobalEuler a)
    {b σ lam : ℝ} (hb₀ : 0 ≤ b) (hb : b < σ) (hσ : σ ≤ 1) (hlam : 0 < lam) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop, ∀ t : ℝ, |t| ≤ 2 * T → T ^ lam ≤ ‖g (line σ t)‖ →
      ∃ R : ℝ, 0 < R ∧ R < 2 - b ∧ R ≤ 2 ∧
        η * Real.log T ≤ ((∑ᶠ u, MeromorphicOn.divisor (fun z => g (2 + t * I + z))
          (ball 0 R) u : ℤ) : ℝ) := by
  obtain ⟨K₁, hK₁, hlow⟩ := h.norm_lower he
  obtain ⟨C, hC, k, hup⟩ := h.regularized_polynomial_on_strip ha (-1) 5
  have hsum : LSeriesSummable a ((5 / 4 : ℝ) : ℂ) := hRam.summable (by simp; norm_num)
  set K₂ : ℝ := ∑' n, ‖LSeries.term a ((5 / 4 : ℝ) : ℂ) n‖ with hK₂def
  have hK₂0 : 0 ≤ K₂ := tsum_nonneg fun n => norm_nonneg _
  have hgL : ∀ s : ℂ, 1 < s.re → g s = LSeries a s := by
    intro s hs
    rw [(h.series s hs).LSeries_eq]
    simp
  have hK₂ : ∀ s : ℂ, 5 / 4 ≤ s.re → ‖g s‖ ≤ K₂ := by
    intro s hs
    rw [hgL s (by linarith)]
    have hs' : ((5 / 4 : ℝ) : ℂ).re ≤ s.re := by simpa using hs
    have h1 : Summable fun n => ‖LSeries.term a s n‖ := (hsum.of_re_le_re hs').norm
    exact (norm_tsum_le_tsum_norm h1).trans
      (Summable.tsum_le_tsum (fun n => LSeries.norm_term_le_of_re_le_re a hs' n) h1 hsum.norm)
  set K : ℝ := max K₁ (Real.log (K₂ + 1)) with hKdef
  have hK : 0 ≤ K := le_max_of_le_left hK₁
  set δ : ℝ := (σ - b) / 4 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set ρ₀ : ℝ := 2 - σ with hρ₀def
  set r₂ : ℝ := ρ₀ + δ with hr₂def
  set θ : ℝ := (Real.log ρ₀ - Real.log (1 / 2)) / (Real.log r₂ - Real.log (1 / 2)) with hθdef
  have hρ₀ : 1 ≤ ρ₀ := by rw [hρ₀def]; linarith
  have hr₂ρ : ρ₀ < r₂ := by rw [hr₂def]; linarith
  have hlogpos : 0 < Real.log r₂ - Real.log (1 / 2) := by
    have := Real.log_lt_log (by norm_num) (show (1 / 2 : ℝ) < r₂ by linarith)
    linarith
  have hθ0 : 0 ≤ θ := by
    rw [hθdef]
    apply div_nonneg _ hlogpos.le
    have := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ ρ₀ by linarith)
    linarith
  have hθ1 : θ < 1 := by
    rw [hθdef, div_lt_one hlogpos]
    have := Real.log_lt_log (by linarith) hr₂ρ
    linarith
  set C' : ℝ := 2 * k + 1 with hC'def
  have hC' : 0 ≤ C' := by rw [hC'def]; positivity
  set β : ℝ := (4 * C' + 44) / δ + 1 with hβdef
  have hβ : 1 ≤ β := by
    rw [hβdef]
    have : 0 ≤ (4 * C' + 44) / δ := by positivity
    linarith
  set η : ℝ := min 1 ((lam / (2 * β)) ^ (1 / (1 - θ)) / 99) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hην : 99 * η ≤ (lam / (2 * β)) ^ (1 / (1 - θ)) := by
    have := min_le_right 1 ((lam / (2 * β)) ^ (1 / (1 - θ)) / 99)
    rw [← hηdef] at this
    linarith
  refine ⟨η, hη0, ?_⟩
  have hlogT := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (3:ℝ),
    hlogT.eventually_ge_atTop ((K + Real.pi + 1) / η),
    hlogT.eventually_ge_atTop (Real.log (C + 1) + 1)] with T hT3 hTK hTC t ht hgt
  have hT0 : 0 < T := by linarith
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hηL : K + Real.pi + 1 ≤ η * Real.log T := by
    rw [div_le_iff₀ hη0] at hTK
    linarith
  set f : ℂ → ℂ := fun z => g (2 + t * I + z) with hfdef
  have hf : Differentiable ℂ f := by
    have := h.entire
    rw [hfdef]
    fun_prop
  have hf0 : f 0 ≠ 0 := by
    have := hlow (2 + t * I + 0) (by simp)
    exact norm_pos_iff.mp ((Real.exp_pos _).trans_le this)
  obtain ⟨R, hRI, hsph⟩ := exists_radius_avoid hf hf0 (show ρ₀ + 2 * δ < ρ₀ + 3 * δ by linarith)
  have hR2 : R ≤ 2 := by
    have := hRI.2
    rw [hρ₀def, hδdef] at this
    linarith
  have hRb : R < 2 - b := by
    have := hRI.2
    rw [hρ₀def, hδdef] at this
    linarith
  have hR1 : 1 < R := by
    have := hRI.1
    linarith
  have hr₂R : r₂ < R := by
    have := hRI.1
    rw [hr₂def]
    linarith
  have hRr : δ ≤ R - r₂ := by
    have := hRI.1
    rw [hr₂def]
    linarith
  refine ⟨R, by linarith, hRb, hR2, ?_⟩
  by_contra hm
  push Not at hm
  set m : ℝ := ((∑ᶠ u, MeromorphicOn.divisor f (ball 0 R) u : ℤ) : ℝ) with hmdef
  have hm0 : 0 ≤ m := by
    rw [hmdef]
    exact_mod_cast finsum_nonneg fun i => divisor_nonneg_of_entire hf _ i
  set A' : ℝ := Real.log ((C + 1) * (3 + |t|) ^ k) + 1 with hA'def
  have hCk : 1 ≤ (C + 1) * (3 + |t|) ^ k :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith [abs_nonneg t]))
  have hA' : 0 < A' := by
    rw [hA'def]
    have := Real.log_nonneg hCk
    linarith
  have hA'L : A' ≤ C' * Real.log T := by
    rw [hA'def, hC'def, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have h3 : Real.log (3 + |t|) ≤ 2 * Real.log T := by
      rw [← Real.log_rpow hT0]
      apply Real.log_le_log (by positivity)
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  obtain ⟨hzero, hbig, hsmall, h0⟩ := cluster_shift_bounds (t := t) h he hC hR2 k hup
    hlow hK₂ (le_max_left _ _) (le_max_right _ _) hK₂0
  set z₀ : ℂ := ((σ - 2 : ℝ) : ℂ) with hz₀def
  have hz₀n : ‖z₀‖ = ρ₀ := by
    rw [hz₀def, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hσ.trans (by norm_num))), hρ₀def]
    ring
  have hfz₀ : f z₀ = g (line σ t) := by
    show g (2 + t * I + ((σ - 2 : ℝ) : ℂ)) = g (line σ t)
    congr 1
    simp only [line]
    push_cast
    ring
  have hgpos : 0 < ‖g (line σ t)‖ := (Real.rpow_pos_of_pos hT0 lam).trans_le hgt
  have hfz : f z₀ ≠ 0 := by rw [hfz₀]; exact norm_pos_iff.mp hgpos
  have hz₁ : 1 / 2 ≤ ‖z₀‖ := by rw [hz₀n]; exact (by norm_num : (1:ℝ) / 2 ≤ 1).trans hρ₀
  have hz₂ : ‖z₀‖ ≤ r₂ := by rw [hz₀n]; exact hr₂ρ.le
  have hr₁ : (1:ℝ) / 2 < r₂ := (by norm_num : (1:ℝ) / 2 < 1).trans_le (hρ₀.trans hr₂ρ.le)
  have hcl := cluster_log_bound (f := f) (R := R) (r := r₂) (K := K) (A := A') (z₀ := z₀)
    hf hR1 hr₁ hr₂R hK hA' hsph hzero hbig hsmall h0 hz₁ hz₂ hfz
  rw [hz₀n, ← hθdef, ← hmdef, hfz₀] at hcl
  have hlow' : lam * Real.log T ≤ Real.log ‖g (line σ t)‖ := by
    rw [← Real.log_rpow hT0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hT0 lam) hgt
  exact cluster_final hK hm0 hR1 hR2 (one_pos.trans_le (hρ₀.trans hr₂ρ.le)) hRr hδ hA' hA'L hC' hL hη0 hη1 hηL hm hβdef
    hθ0 hθ1 hlam hην (hlow'.trans hcl)

end Selberg

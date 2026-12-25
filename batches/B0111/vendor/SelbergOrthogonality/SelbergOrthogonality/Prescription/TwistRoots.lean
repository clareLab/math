module

public import SelbergDefinitions.Prescription.TwistRoots
public import SelbergOrthogonality.Prescription.TwistPoly
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

noncomputable section

open Polynomial Filter Topology
open scoped ComplexConjugate

namespace Selberg.Prescription

theorem re_one_sub_pos {z : ℂ} (hz : ‖z‖ < 1) (φ : ℝ) :
    0 < (1 - z * Complex.exp (φ * Complex.I)).re := by
  have h1 : ‖z * Complex.exp (φ * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz
  have h2 := Complex.re_le_norm (z * Complex.exp (φ * Complex.I))
  rw [Complex.sub_re, Complex.one_re]
  linarith

theorem mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) (φ : ℝ) :
    1 - z * Complex.exp (φ * Complex.I) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_one_sub_pos hz φ))

theorem abs_im_log_lt {z : ℂ} (hz : ‖z‖ < 1) (φ : ℝ) :
    |(Complex.log (1 - z * Complex.exp (φ * Complex.I))).im| < Real.pi / 2 := by
  rw [Complex.log_im]
  exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_one_sub_pos hz φ))

theorem phase_bounds (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (φ : ℝ) :
    d * φ - Real.pi < phase d (φ, z) ∧ phase d (φ, z) < d * φ + Real.pi := by
  have h := abs_lt.mp (abs_im_log_lt hz φ)
  simp only [phase]
  constructor <;> linarith [h.1, h.2]

theorem phase_periodic (d : ℕ) (z : ℂ) (φ : ℝ) :
    phase d (φ + 2 * Real.pi, z) = phase d (φ, z) + 2 * Real.pi * d := by
  have he : Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (φ * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, mul_one]
  simp only [phase, he]
  ring

theorem re_div_one_sub {u : ℂ} (hu : ‖u‖ < 1) : -1 < 2 * (u / (1 - u)).re := by
  have hn : u.re ^ 2 + u.im ^ 2 < 1 := by
    have h := Complex.sq_norm u
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg u]
  have hN : 0 < (1 - u.re) ^ 2 + u.im ^ 2 := by
    have : u.re < 1 := by nlinarith [sq_nonneg u.im]
    nlinarith [sq_nonneg u.im]
  rw [Complex.div_re, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
  rw [← add_div, ← mul_div_assoc, lt_div_iff₀ (by nlinarith)]
  nlinarith

theorem hasDerivAt_phase (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (φ : ℝ) :
    HasDerivAt (fun ψ : ℝ => phase d (ψ, z))
      (d + 2 * ((z * Complex.exp (φ * Complex.I)) / (1 - z * Complex.exp (φ * Complex.I))).re)
      φ := by
  have h1 : HasDerivAt (fun ψ : ℝ => ((ψ : ℂ) * Complex.I)) Complex.I φ := by
    simpa using (hasDerivAt_id φ).ofReal_comp.mul_const Complex.I
  have h2 := h1.cexp
  have h3 := (h2.const_mul z).const_sub 1
  have h4 := h3.clog_real (mem_slitPlane hz φ)
  have h5 := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt φ h4
  have h6 := ((hasDerivAt_id φ).const_mul (d : ℝ)).sub (h5.const_mul 2)
  convert h6 using 1
  · funext ψ
    simp [phase]
  · rw [Complex.imCLM_apply, mul_one,
      show -(z * (Complex.exp (φ * Complex.I) * Complex.I)) / (1 - z * Complex.exp (φ * Complex.I)) =
        -Complex.I * ((z * Complex.exp (φ * Complex.I)) / (1 - z * Complex.exp (φ * Complex.I))) by
        ring]
    simp only [Complex.mul_im, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im]
    ring

theorem deriv_phase_pos (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (φ : ℝ) :
    (d : ℝ) - 1 <
      d + 2 * ((z * Complex.exp (φ * Complex.I)) / (1 - z * Complex.exp (φ * Complex.I))).re := by
  have hu : ‖z * Complex.exp (φ * Complex.I)‖ < 1 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hz
  linarith [re_div_one_sub hu]

theorem phase_strictMono {d : ℕ} (hd : 1 ≤ d) {z : ℂ} (hz : ‖z‖ < 1) :
    StrictMono fun φ : ℝ => phase d (φ, z) := by
  apply strictMono_of_deriv_pos
  intro φ
  rw [(hasDerivAt_phase d hz φ).deriv]
  have := deriv_phase_pos d hz φ
  have : (1 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem phase_continuous (d : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    Continuous fun φ : ℝ => phase d (φ, z) :=
  continuous_iff_continuousAt.mpr fun φ => (hasDerivAt_phase d hz φ).continuousAt

theorem phase_surjective {d : ℕ} (hd : 1 ≤ d) {z : ℂ} (hz : ‖z‖ < 1) :
    Function.Surjective fun φ : ℝ => phase d (φ, z) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  apply (phase_continuous d hz).surjective
  · refine tendsto_atTop_mono (fun φ => (phase_bounds d hz φ).1.le) ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hd')
  · refine tendsto_atBot_mono (fun φ => (phase_bounds d hz φ).2.le) ?_
    exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hd')

theorem phase_rootAngle {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    phase d (rootAngle d ε z j, z) = target ε j :=
  Classical.epsilon_spec (phase_surjective hd hz (target ε j))

theorem rootAngle_unique {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) {φ : ℝ}
    (h : phase d (φ, z) = target ε j) : φ = rootAngle d ε z j :=
  (phase_strictMono hd hz).injective (h.trans (phase_rootAngle hd ε hz j).symm)

theorem rootAngle_lt {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z : ℂ} (hz : ‖z‖ < 1) {j k : ℕ}
    (hjk : j < k) : rootAngle d ε z j < rootAngle d ε z k := by
  apply (phase_strictMono hd hz).lt_iff_lt.mp
  show phase d _ < phase d _
  rw [phase_rootAngle hd ε hz, phase_rootAngle hd ε hz, target, target]
  have : (j : ℝ) < k := by exact_mod_cast hjk
  have := Real.pi_pos
  nlinarith

theorem rootAngle_lt_add {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z : ℂ} (hz : ‖z‖ < 1) {j k : ℕ}
    (_hjk : j ≤ k) (hk : k < d) : rootAngle d ε z k < rootAngle d ε z j + 2 * Real.pi := by
  apply (phase_strictMono hd hz).lt_iff_lt.mp
  show phase d _ < phase d _
  rw [phase_periodic, phase_rootAngle hd ε hz, phase_rootAngle hd ε hz, target, target]
  have : (k : ℝ) < j + d := by exact_mod_cast (show k < j + d by omega)
  have := Real.pi_pos
  nlinarith

theorem conj_exp_mul_I (φ : ℝ) :
    conj (Complex.exp (φ * Complex.I)) = Complex.exp (-(φ : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

theorem exp_mul_I_mul_conj (φ : ℝ) :
    Complex.exp (φ * Complex.I) * conj (Complex.exp (φ * Complex.I)) = 1 := by
  rw [conj_exp_mul_I, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

theorem twistPoly_eval_circle {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z : ℂ} (hz : ‖z‖ < 1) (φ : ℝ) :
    (twistPoly d ε z).eval (Complex.exp (φ * Complex.I)) =
      (1 - z * Complex.exp (φ * Complex.I)) *
        (1 + ε * Complex.exp (phase d (φ, z) * Complex.I)) := by
  set T := Complex.exp (φ * Complex.I) with hT
  set w := 1 - z * T with hw
  have hTT : T * conj T = 1 := exp_mul_I_mul_conj φ
  have hpow : T ^ d = T ^ (d - 1) * T := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have step1 : (twistPoly d ε z).eval T = w + ε * T ^ d * conj w := by
    simp only [twistPoly, eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow, hw,
      map_sub, map_one, map_mul]
    rw [hpow]
    linear_combination (ε * conj z * T ^ (d - 1)) * hTT
  have hw0 : w ≠ 0 := by
    intro h; have := re_one_sub_pos hz φ; rw [← hT, ← hw, h] at this; simp at this
  set ℓ := Complex.log w with hℓ
  have hwℓ : Complex.exp ℓ = w := Complex.exp_log hw0
  have hconj : conj w = Complex.exp (conj ℓ) := by rw [Complex.exp_conj, hwℓ]
  have hTd : T ^ d = Complex.exp (d * (φ * Complex.I)) := by
    rw [hT, ← Complex.exp_nat_mul]
  have hsum : ℓ + (phase d (φ, z) : ℂ) * Complex.I = d * (φ * Complex.I) + conj ℓ := by
    apply Complex.ext <;> simp [phase, ← hT, ← hw, ← hℓ]; ring
  rw [step1, hconj, hTd]
  calc w + ε * Complex.exp (d * (φ * Complex.I)) * Complex.exp (conj ℓ)
      = w + ε * Complex.exp (ℓ + (phase d (φ, z) : ℂ) * Complex.I) := by
        rw [hsum, Complex.exp_add]; ring
    _ = w * (1 + ε * Complex.exp ((phase d (φ, z) : ℂ) * Complex.I)) := by
        rw [Complex.exp_add, hwℓ]; ring

theorem exp_target {ε : ℂ} (hε : ε ^ 2 = 1) (j : ℕ) :
    Complex.exp (target ε j * Complex.I) = -ε := by
  have hn : ‖-ε‖ = 1 := by
    have h := congrArg norm hε
    rw [norm_pow, norm_one] at h
    rw [norm_neg]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ε) (by norm_num)).mp h
  have h1 := Complex.norm_mul_exp_arg_mul_I (-ε)
  rw [hn, Complex.ofReal_one, one_mul] at h1
  have h2 : Complex.exp (((2 * Real.pi * j : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show (((2 * Real.pi * j : ℝ) : ℂ) * Complex.I) = j * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [target, Complex.ofReal_add, add_mul, Complex.exp_add, h1, h2, mul_one]

theorem twistPoly_eval_rootPoint {d : ℕ} (hd : 1 ≤ d) {ε : ℂ} (hε : ε ^ 2 = 1) {z : ℂ}
    (hz : ‖z‖ < 1) (j : ℕ) : (twistPoly d ε z).eval (rootPoint d ε z j) = 0 := by
  rw [rootPoint, twistPoly_eval_circle hd ε hz, phase_rootAngle hd ε hz, exp_target hε]
  rw [show 1 + ε * -ε = 1 - ε ^ 2 by ring, hε, sub_self, mul_zero]

theorem norm_rootPoint (d : ℕ) (ε z : ℂ) (j : ℕ) : ‖rootPoint d ε z j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem norm_recRoot (d : ℕ) (ε z : ℂ) (j : ℕ) : ‖recRoot d ε z j‖ = 1 := by
  rw [recRoot, show -(rootAngle d ε z j : ℂ) * Complex.I = ((-rootAngle d ε z j : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem recRoot_mul_rootPoint (d : ℕ) (ε z : ℂ) (j : ℕ) :
    recRoot d ε z j * rootPoint d ε z j = 1 := by
  rw [recRoot, rootPoint, ← Complex.exp_add]
  ring_nf
  exact Complex.exp_zero

theorem rootPoint_injective {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    Set.InjOn (rootPoint d ε z) (Set.Iio d) := by
  have key : ∀ j k : ℕ, j < k → k < d → rootPoint d ε z j ≠ rootPoint d ε z k := by
    intro j k hjk hk h
    rw [rootPoint, rootPoint, Complex.exp_eq_exp_iff_exists_int] at h
    obtain ⟨n, hn⟩ := h
    have hre := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul, add_zero,
      mul_one, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, sub_zero] at hre
    have h1 := rootAngle_lt hd ε hz hjk
    have h2 := rootAngle_lt_add hd ε hz hjk.le hk
    have hpi := Real.pi_pos
    have hn1 : (n : ℝ) < 0 := by nlinarith
    have hn2 : (-1 : ℝ) < n := by nlinarith
    have hn1' : n < 0 := by exact_mod_cast hn1
    have hn2' : -1 < n := by exact_mod_cast hn2
    omega
  intro j hj k hk h
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact absurd h (key j k hjk hk)
  · rfl
  · exact absurd h.symm (key k j hjk hj)

theorem twistPoly_factor {d : ℕ} (hd : 3 ≤ d) {ε : ℂ} (hε : ε ^ 2 = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    twistPoly d ε z = ∏ j : Fin d, (1 - C (recRoot d ε z j) * X) := by
  have hd1 : 1 ≤ d := by omega
  let f : Option (Fin d) → ℂ := fun o => o.elim 0 fun j => rootPoint d ε z j
  have hf : Function.Injective f := by
    intro a b h
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some k =>
        have := norm_rootPoint d ε z k
        simp only [f, Option.elim] at h
        rw [← h, norm_zero] at this; exact absurd this zero_ne_one
    | some j =>
      cases b with
      | none =>
        have := norm_rootPoint d ε z j
        simp only [f, Option.elim] at h
        rw [h, norm_zero] at this; exact absurd this zero_ne_one
      | some k =>
        simp only [f, Option.elim] at h
        exact congrArg some (Fin.ext (rootPoint_injective hd1 ε hz j.isLt k.isLt h))
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hf
  · intro o
    cases o with
    | none =>
      simp only [f, Option.elim, eval_prod, eval_sub, eval_one, eval_mul, eval_C, eval_X,
        mul_zero, sub_zero, Finset.prod_const_one]
      rw [← coeff_zero_eq_eval_zero, twistPoly_coeff_zero hd]
    | some j =>
      simp only [f, Option.elim]
      rw [twistPoly_eval_rootPoint hd1 hε hz, eval_prod]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [recRoot_mul_rootPoint]
  · rw [Fintype.card_option, Fintype.card_fin]
    apply max_lt
    · have : (twistPoly d ε z).natDegree ≤ d := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        exact twistPoly_coeff_eq_zero hd ε z (by exact_mod_cast hk)
      omega
    · have hle : ∀ j : Fin d, (1 - C (recRoot d ε z j) * X).natDegree ≤ 1 := fun j =>
        (natDegree_sub_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_le _ _).trans natDegree_X_le))
      have : (∏ j : Fin d, (1 - C (recRoot d ε z j) * X)).natDegree ≤ d := by
        calc _ ≤ ∑ j : Fin d, (1 - C (recRoot d ε z j) * X).natDegree := natDegree_prod_le _ _
          _ ≤ ∑ _j : Fin d, (1 : ℕ) := by
            apply Finset.sum_le_sum; intro j _; exact hle j
          _ = d := by simp
      omega

theorem analyticAt_phase (d : ℕ) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) : AnalyticAt ℝ (phase d) q := by
  have hc : AnalyticAt ℝ (fun q : ℝ × ℂ => (q.1 : ℂ) * Complex.I) q :=
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)).analyticAt q).mul analyticAt_const
  have he : AnalyticAt ℝ (fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * Complex.I)) q :=
    (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hc
  have hm : AnalyticAt ℝ (fun q : ℝ × ℂ => 1 - q.2 * Complex.exp ((q.1 : ℂ) * Complex.I)) q :=
    analyticAt_const.sub (analyticAt_snd.mul he)
  have hl : AnalyticAt ℝ
      (fun q : ℝ × ℂ => Complex.log (1 - q.2 * Complex.exp ((q.1 : ℂ) * Complex.I))) q :=
    AnalyticAt.comp (g := Complex.log)
      (f := fun q : ℝ × ℂ => 1 - q.2 * Complex.exp ((q.1 : ℂ) * Complex.I))
      ((analyticAt_clog (mem_slitPlane hq q.1)).restrictScalars (𝕜 := ℝ)) hm
  have hi := (Complex.imCLM.analyticAt _).comp hl
  exact (analyticAt_const.mul analyticAt_fst).sub (analyticAt_const.mul hi)

def phaseMap (d : ℕ) (q : ℝ × ℂ) : ℝ × ℂ := (phase d q, q.2)

theorem rootAngle_analyticAt {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (j : ℕ) :
    AnalyticAt ℝ (fun z => rootAngle d ε z j) z₀ := by
  set φ₀ := rootAngle d ε z₀ j with hφ₀
  set q₀ : ℝ × ℂ := (φ₀, z₀) with hq₀def
  have hG : AnalyticAt ℝ (phase d) q₀ := analyticAt_phase d hz₀
  have hΦ : AnalyticAt ℝ (phaseMap d) q₀ := hG.prod analyticAt_snd
  set A := fderiv ℝ (phase d) q₀ with hAdef
  have hA : HasFDerivAt (phase d) A q₀ := hG.differentiableAt.hasFDerivAt
  have hpath : HasDerivAt (fun φ : ℝ => ((φ, z₀) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) φ₀ :=
    (hasDerivAt_id φ₀).prodMk (hasDerivAt_const φ₀ z₀)
  have h1 : HasDerivAt ((phase d) ∘ fun φ : ℝ => ((φ, z₀) : ℝ × ℂ)) (A ((1 : ℝ), (0 : ℂ))) φ₀ :=
    hA.comp_hasDerivAt φ₀ hpath
  have ha := h1.unique (hasDerivAt_phase d hz₀ φ₀)
  have ha0 : A ((1 : ℝ), (0 : ℂ)) ≠ 0 := by
    rw [ha]
    have := deriv_phase_pos d hz₀ φ₀
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set a := A ((1 : ℝ), (0 : ℂ)) with hadef
  have hlin : ∀ (h : ℝ) (v : ℂ), A (h, v) = h * a + A ((0 : ℝ), v) := by
    intro h v
    have : ((h, v) : ℝ × ℂ) = h • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), v) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  let L : ℝ × ℂ →L[ℝ] ℝ × ℂ := A.prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  let M : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (a⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℂ -
      A.comp ((ContinuousLinearMap.inr ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hleft : Function.LeftInverse M L := by
    intro x
    obtain ⟨h, v⟩ := x
    ext
    · simp only [L, M, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
        FunLike.coe_sub, ContinuousLinearMap.coe_comp, Pi.smul_apply,
        Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, smul_eq_mul]
      rw [hlin h v]
      field_simp
      ring
    · rfl
  have hright : Function.RightInverse M L := by
    intro x
    obtain ⟨s, v⟩ := x
    ext
    · simp only [L, M, ContinuousLinearMap.prod_apply, FunLike.coe_smul,
        FunLike.coe_sub, ContinuousLinearMap.coe_comp, Pi.smul_apply,
        Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, smul_eq_mul]
      rw [hlin]
      field_simp
      ring
    · rfl
  let i : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := ContinuousLinearEquiv.equivOfInverse L M hleft hright
  have hL : HasFDerivAt (phaseMap d) L q₀ := hA.prodMk hasFDerivAt_snd
  have hderiv : fderiv ℝ (phaseMap d) q₀ = (i : ℝ × ℂ →L[ℝ] ℝ × ℂ) := hL.fderiv
  have hs : HasStrictFDerivAt (phaseMap d) (i : ℝ × ℂ →L[ℝ] ℝ × ℂ) q₀ := by
    have := hΦ.hasStrictFDerivAt
    rwa [hderiv] at this
  set R := hs.toOpenPartialHomeomorph (phaseMap d) with hRdef
  have hR : AnalyticAt ℝ R.symm (R q₀) :=
    R.analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source hΦ hderiv
  have hq₀ : R q₀ = (target ε j, z₀) := by
    simp only [hRdef, HasStrictFDerivAt.toOpenPartialHomeomorph_coe, phaseMap, q₀]
    rw [phase_rootAngle hd ε hz₀]
  rw [hq₀] at hR
  let ψ : ℂ → ℝ := fun z => (R.symm (target ε j, z)).1
  have hpt : AnalyticAt ℝ (fun z : ℂ => ((target ε j, z) : ℝ × ℂ)) z₀ :=
    analyticAt_const.prod analyticAt_id
  have hψ : AnalyticAt ℝ ψ z₀ := analyticAt_fst.comp (hR.comp hpt)
  have hev : ∀ᶠ z in 𝓝 z₀, phaseMap d (R.symm (target ε j, z)) = (target ε j, z) := by
    have h1 := hs.eventually_right_inverse
    rw [HasStrictFDerivAt.localInverse_def] at h1
    change ∀ᶠ y in 𝓝 (R q₀), phaseMap d (R.symm y) = y at h1
    rw [hq₀] at h1
    have hc : Tendsto (fun z : ℂ => ((target ε j, z) : ℝ × ℂ)) (𝓝 z₀) (𝓝 (target ε j, z₀)) :=
      hpt.continuousAt.tendsto
    exact hc.eventually h1
  have hball : ∀ᶠ z in 𝓝 z₀, ‖z‖ < 1 := by
    have : Metric.ball (0 : ℂ) 1 ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds (by simpa using hz₀)
    filter_upwards [this] with z hz
    simpa using hz
  have heq : (fun z => rootAngle d ε z j) =ᶠ[𝓝 z₀] ψ := by
    filter_upwards [hev, hball] with z hz hz1
    have h2 : (R.symm (target ε j, z)).2 = z := congrArg Prod.snd hz
    have h3 : phase d (R.symm (target ε j, z)) = target ε j := congrArg Prod.fst hz
    have h4 : phase d ((R.symm (target ε j, z)).1, z) = target ε j := by
      have he : ((R.symm (target ε j, z)).1, z) = R.symm (target ε j, z) := Prod.ext rfl h2.symm
      rw [he]; exact h3
    exact (rootAngle_unique hd ε hz1 j h4).symm
  exact hψ.congr heq.symm

theorem recRoot_analyticAt {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) {z₀ : ℂ} (hz₀ : ‖z₀‖ < 1) (j : ℕ) :
    AnalyticAt ℝ (fun z => recRoot d ε z j) z₀ := by
  have h1 := (Complex.ofRealCLM.analyticAt _).comp (rootAngle_analyticAt hd ε hz₀ j)
  have h2 : AnalyticAt ℝ (fun z => -((rootAngle d ε z j : ℝ) : ℂ) * Complex.I) z₀ :=
    h1.neg.mul analyticAt_const
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp h2

theorem recRoot_fderiv_bound {d : ℕ} (hd : 1 ≤ d) (ε : ℂ) (j : ℕ) :
    ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ‖fderiv ℝ (fun z => recRoot d ε z j) z‖ ≤ M := by
  have han : AnalyticOnNhd ℝ (fun z => recRoot d ε z j) (Metric.ball 0 1) := fun z hz =>
    recRoot_analyticAt hd ε (by simpa using hz) j
  have hcd : ContDiffOn ℝ 1 (fun z => recRoot d ε z j) (Metric.ball 0 1) :=
    han.contDiffOn_of_completeSpace
  have hcont := hcd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
  have hsub : Metric.closedBall (0 : ℂ) (3 / 4) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (3 / 4)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  exact ⟨M, fun z hz => hM z (by simpa using hz)⟩

end Selberg.Prescription

namespace Selberg

open Selberg.Prescription

theorem twistPoly_roots {d : ℕ} (hd : 3 ≤ d) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ α : Fin d → ℂ → ℂ,
      (∀ z, ‖z‖ < 1 → twistPoly d ε z = ∏ j, (1 - C (α j z) * X)) ∧
      (∀ z, ‖z‖ < 1 → (twistPoly d ε z).natDegree = d ∧ (twistPoly d ε z).roots.Nodup ∧
        (twistPoly d ε z).roots.card = d ∧ ∀ T ∈ (twistPoly d ε z).roots, ‖T‖ = 1) ∧
      (∀ j z, ‖α j z‖ = 1) ∧
      (∀ z, ‖z‖ < 1 → Function.Injective fun j => α j z) ∧
      (∀ j, AnalyticOnNhd ℝ (α j) (Metric.ball 0 1)) ∧
      (∃ M : ℝ, ∀ j z, ‖z‖ ≤ 3 / 4 → ‖fderiv ℝ (α j) z‖ ≤ M) ∧
      (∀ z, ‖z‖ < 1 → ∀ k, 1 ≤ k → k ≤ d - 2 → ∑ j, α j z ^ k = z ^ k) ∧
      (∀ z, ‖z‖ < 1 → ∏ j, α j z = (-1) ^ d * ε) := by
  have hd1 : 1 ≤ d := by omega
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε0 : ε ≠ 0 := by rintro rfl; norm_num at hε2
  refine ⟨fun j z => recRoot d ε z j, fun z hz => twistPoly_factor hd hε2 hz, ?_,
    fun j z => norm_recRoot d ε z j, ?_, fun j z hz => recRoot_analyticAt hd1 ε (by simpa using hz) j,
    ?_, fun z hz k hk hkd => twistPoly_power_sums hd (twistPoly_factor hd hε2 hz) hk hkd,
    fun z hz => twistPoly_prod_roots hd (twistPoly_factor hd hε2 hz)⟩
  · intro z hz
    have hdeg := natDegree_twistPoly hd hε0 z
    have hne : twistPoly d ε z ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; omega
    let S : Multiset ℂ := (Finset.univ : Finset (Fin d)).val.map fun j : Fin d => rootPoint d ε z (j : ℕ)
    have hS : S.Nodup := by
      apply Multiset.Nodup.map_on _ Finset.univ.nodup
      intro j _ k _ h
      exact Fin.ext (rootPoint_injective hd1 ε hz j.isLt k.isLt h)
    have hle : S ≤ (twistPoly d ε z).roots := by
      rw [Multiset.le_iff_subset hS]
      intro T hT
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hT
      rw [mem_roots hne]
      exact twistPoly_eval_rootPoint hd1 hε2 hz j
    have hcardS : S.card = d := by simp [S]
    have heq : S = (twistPoly d ε z).roots :=
      Multiset.eq_of_le_of_card_le hle (by
        have hc := card_roots' (twistPoly d ε z)
        rw [hdeg] at hc
        rw [hcardS]
        exact hc)
    refine ⟨hdeg, heq ▸ hS, by rw [← heq, hcardS], ?_⟩
    intro T hT
    rw [← heq] at hT
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hT
    exact norm_rootPoint d ε z j
  · intro z hz j k h
    have h' : recRoot d ε z j * rootPoint d ε z k = 1 := by
      simp only at h; rw [h]; exact recRoot_mul_rootPoint d ε z k
    have hj := recRoot_mul_rootPoint d ε z j
    have hr : rootPoint d ε z j = rootPoint d ε z k := by
      have hne : recRoot d ε z j ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hj; exact zero_ne_one hj
      exact mul_left_cancel₀ hne (hj.trans h'.symm)
    exact Fin.ext (rootPoint_injective hd1 ε hz j.isLt k.isLt hr)
  · have hb := fun j : Fin d => recRoot_fderiv_bound hd1 ε j
    choose M hM using hb
    refine ⟨∑ j, |M j|, fun j z hz => (hM j z hz).trans ?_⟩
    exact (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (M i))
      (Finset.mem_univ j))

end Selberg

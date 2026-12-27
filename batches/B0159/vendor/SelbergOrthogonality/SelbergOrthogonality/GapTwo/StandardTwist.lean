module

public import SelbergOrthogonality.GapTwo.StdHolo
public import Mathlib.Analysis.Complex.LocallyUniformLimit

@[expose] public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

theorem rho_self {A : Archimedean} {α : ℝ} {N : ℕ} (hN : (N : ℝ) = nAlpha A α) : rho A α N = 0 := by
  unfold rho; rw [hN, sub_self]

theorem En_self {A : Archimedean} {α : ℝ} {N : ℕ} (hN : (N : ℝ) = nAlpha A α) (t : ℝ) :
    En A α N t = 1 := by
  unfold En; rw [rho_self hN]; simp

theorem log_gap {N n : ℕ} (hN : 0 < N) (hn : 0 < n) (hne : n ≠ N) :
    Real.log (N + 1) - Real.log N ≤ |Real.log n - Real.log N| := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 : (n : ℝ) ≤ N - 1 := by
      have : n + 1 ≤ N := h
      have : (n : ℝ) + 1 ≤ N := by exact_mod_cast this
      linarith
    have hN1 : (1 : ℝ) ≤ N - 1 + 1 := by linarith
    rw [abs_of_neg (by linarith [Real.log_lt_log hn' (by linarith : (n : ℝ) < N)])]
    have h2 : Real.log n ≤ Real.log (N - 1) := Real.log_le_log hn' h1
    have hpos : 0 < (N : ℝ) - 1 := by linarith
    have h3 : Real.log (N - 1) + Real.log (N + 1) ≤ 2 * Real.log N := by
      rw [← Real.log_mul hpos.ne' (by positivity), show 2 * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ 2) by
        rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by nlinarith)
    linarith
  · have h1 : (N : ℝ) + 1 ≤ n := by exact_mod_cast h
    rw [abs_of_pos (by linarith [Real.log_lt_log hN' (by linarith : (N : ℝ) < n)])]
    linarith [Real.log_le_log (by positivity) h1]

theorem norm_tauN_ge {A : Archimedean} (hd : 0 < A.degree) {α : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : (N : ℝ) = nAlpha A α) {n : ℕ} (hn : n ≠ 0) (hne : n ≠ N) :
    (Real.log (N + 1) - Real.log N) / A.degree ≤ ‖tauN A α n‖ := by
  unfold tauN rho
  rw [← hN, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hd]
  exact div_le_div_of_nonneg_right (log_gap hN0 (Nat.pos_of_ne_zero hn) hne) hd.le

theorem tauN_ne_zero {A : Archimedean} (hd : 0 < A.degree) {α : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : (N : ℝ) = nAlpha A α) {n : ℕ} (hn : n ≠ 0) (hne : n ≠ N) : tauN A α n ≠ 0 := by
  intro h
  have h1 := norm_tauN_ge hd hN0 hN hn hne
  rw [h, norm_zero] at h1
  have h2 : 0 < (Real.log (N + 1) - Real.log N) / A.degree := by
    refine div_pos ?_ hd
    have : Real.log N < Real.log (N + 1) :=
      Real.log_lt_log (by exact_mod_cast hN0) (by linarith)
    linarith
  linarith

theorem eN_eq (A : Archimedean) (α : ℝ) {n : ℕ} (hn : n ≠ 0) :
    eN A α n = (n : ℝ) ^ (cLine / A.degree) * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α))) := by
  unfold eN; exact exp_rho_eq A hn _

theorem betaS_sub_one (A : Archimedean) (hd : 0 < A.degree) (s : ℂ) :
    betaS A s - 1 = A.degree * (s - (sZero A : ℂ)) := by
  unfold betaS sZero
  have : (A.degree : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  push_cast
  field_simp
  ring

theorem betaS_sZero (A : Archimedean) (hd : 0 < A.degree) : betaS A (sZero A : ℂ) = 1 := by
  have := betaS_sub_one A hd (sZero A : ℂ)
  rw [sub_self, mul_zero, sub_eq_zero] at this
  exact this

theorem norm_betaS_le (A : Archimedean) (hd2 : A.degree < 2) (hd : 0 < A.degree) {s : ℂ}
    (hs : ‖s‖ ≤ 3) : ‖betaS A s‖ ≤ 7 := by
  unfold betaS
  have h1 : ‖(A.degree : ℂ) * s‖ ≤ 6 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]; nlinarith [norm_nonneg s]
  have h2 : ‖((A.degree : ℂ) - 1) / 2‖ ≤ 1 := by
    rw [show ((A.degree : ℂ) - 1) / 2 = (((A.degree - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  exact (norm_sub_le _ _).trans (by linarith)

def JmF (A : Archimedean) (α V : ℝ) (N n : ℕ) (s : ℂ) : ℂ :=
  if n = N then 0 else Jt A α V n (betaS A s)

def termF (a : Coeff) (C₀ : ℝ) (A : Archimedean) (α V : ℝ) (N n : ℕ) (s : ℂ) : ℂ :=
  conj (a n) * (n : ℂ) ^ (s - 1) * (Ap A α V n s + Bp C₀ A α V n s + cS C₀ A s * JmF A α V N n s)

def PieceHyp (C₀ : ℝ) (A : Archimedean) (α V K : ℝ) : Prop := ∀ n : ℕ,
  (DifferentiableOn ℂ (Ap A α V n) (domD A) ∧ ∀ s ∈ domD A, ‖Ap A α V n s‖ ≤ K * eN A α n) ∧
  (DifferentiableOn ℂ (Bp C₀ A α V n) (domD A) ∧ ∀ s ∈ domD A, ‖Bp C₀ A α V n s‖ ≤ K * eN A α n) ∧
  (DifferentiableOn ℂ (Ij A α V n) (domD A) ∧ ∀ s ∈ domD A, ‖Ij A α V n s‖ ≤ K * eN A α n)

theorem Jt_eq (A : Archimedean) (α V : ℝ) (n : ℕ) (s : ℂ) :
    Jt A α V n (betaS A s) = -(wline V ^ (-betaS A s) * En A α n V) / (Complex.I * tauN A α n) +
      betaS A s / tauN A α n * Ij A α V n s := rfl

theorem termF_zero {a : Coeff} (C₀ : ℝ) (A : Archimedean) (α V : ℝ) (N : ℕ) (s : ℂ) :
    termF a C₀ A α V N 0 s = 0 := by
  simp [termF]

theorem termF_diff {a : Coeff} {C₀ : ℝ} {A : Archimedean} {α V K : ℝ}
    (hp : PieceHyp C₀ A α V K) (N n : ℕ) : DifferentiableOn ℂ (termF a C₀ A α V N n) (domD A) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (differentiableOn_const (0 : ℂ)).congr fun s _ => termF_zero C₀ A α V N s
  obtain ⟨⟨hA, -⟩, ⟨hB, -⟩, ⟨hI, -⟩⟩ := hp n
  unfold termF
  refine DifferentiableOn.mul ?_ ?_
  · refine DifferentiableOn.const_mul ?_ _
    exact fun s _ => (((differentiableAt_id.sub_const 1).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hn))).differentiableWithinAt)
  · refine (hA.add hB).add ((differentiable_cS C₀ A).differentiableOn.mul ?_)
    unfold JmF
    by_cases hnN : n = N
    · simp only [hnN, ite_true]; exact differentiableOn_const _
    · simp only [hnN, ite_false, Jt_eq]
      refine DifferentiableOn.add ?_ ?_
      · refine DifferentiableOn.div_const (DifferentiableOn.neg (DifferentiableOn.mul_const ?_ _)) _
        exact fun s _ => ((differentiable_betaS A s).neg.const_cpow
          (Or.inl (wline_ne_zero V))).differentiableWithinAt
      · exact ((differentiable_betaS A).differentiableOn.div_const _).mul hI

theorem termF_bound {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd1 : 1 < A.degree) (hd2 : A.degree < 2) {C₀ : ℝ} (hC₀ : 0 < C₀) {α V K : ℝ}
    (hK : 0 ≤ K) (hp : PieceHyp C₀ A α V K) {N : ℕ} (hN0 : 0 < N)
    (hN : (N : ℝ) = nAlpha A α) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ s ∈ domD A, ‖termF a C₀ A α V N n s‖ ≤ u n := by
  have hd : 0 < A.degree := by linarith
  obtain ⟨Kc, hKc, hcS⟩ := cS_bound C₀ hC₀ A
  set τm := (Real.log (N + 1) - Real.log N) / A.degree with hτm
  have hτm0 : 0 < τm := by
    refine div_pos ?_ hd
    have : Real.log N < Real.log (N + 1) := Real.log_lt_log (by exact_mod_cast hN0) (by linarith)
    linarith
  set KJ := (Real.exp (π * 2) + 7 * K) / τm with hKJ
  have hKJ0 : 0 ≤ KJ := by positivity
  have hJ : ∀ n, n ≠ 0 → ∀ s ∈ domD A, ‖JmF A α V N n s‖ ≤ KJ * eN A α n := by
    intro n hn0 s hs
    unfold JmF
    by_cases hnN : n = N
    · simp only [hnN, ite_true, norm_zero]; exact mul_nonneg hKJ0 (Real.exp_pos _).le
    simp only [hnN, ite_false]
    obtain ⟨hβ, -, hsS, -⟩ := domD_props A hd1 hs
    have hτ := norm_tauN_ge hd hN0 hN hn0 hnN
    have hτ0 : 0 < ‖tauN A α n‖ := lt_of_lt_of_le hτm0 hτ
    have him := abs_im_betaS_domD A hd1 hd2 hs
    have hIj := (hp n).2.2.2 s hs
    rw [Jt_eq]
    have h1 : ‖wline V ^ (-betaS A s)‖ ≤ Real.exp (π * 2) := by
      refine (norm_wline_cpow_le _ V).trans ?_
      have : ‖wline V‖ ^ (-(betaS A s).re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (one_le_norm_wline V) (by linarith)
      calc ‖wline V‖ ^ (-(betaS A s).re) * Real.exp (π * |(betaS A s).im|)
          ≤ 1 * Real.exp (π * 2) := mul_le_mul this (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left him pi_pos.le)) (by positivity) zero_le_one
        _ = _ := one_mul _
    have h2 := norm_betaS_le A hd2 hd hsS
    calc ‖-(wline V ^ (-betaS A s) * En A α n V) / (Complex.I * tauN A α n) +
          betaS A s / tauN A α n * Ij A α V n s‖
        ≤ ‖wline V ^ (-betaS A s)‖ * eN A α n / ‖tauN A α n‖ +
            ‖betaS A s‖ / ‖tauN A α n‖ * ‖Ij A α V n s‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_En, norm_mul,
            norm_div]
          rfl
      _ ≤ Real.exp (π * 2) * eN A α n / τm + 7 / τm * (K * eN A α n) := by
          have hen : 0 ≤ eN A α n := (Real.exp_pos _).le
          gcongr
      _ = KJ * eN A α n := by rw [hKJ]; ring
  set σ'' : ℝ := -(1 / 2) - cLine / A.degree with hσ''
  have hσ''1 : 1 < σ'' := by
    rw [hσ'', cLine]
    have : 9 / 4 < 9 / 2 / A.degree := by rw [lt_div_iff₀ hd]; nlinarith
    have e : -9 / 2 / A.degree = -(9 / 2 / A.degree) := by ring
    rw [e]; linarith
  set E₀ := Real.exp (-(cLine / A.degree * Real.log (nAlpha A α))) with hE₀
  have hsum := summable_norm_term h (s := (σ'' : ℂ)) (by rw [Complex.ofReal_re]; exact hσ''1)
  refine ⟨fun n => ‖LSeries.term a σ'' n‖ * E₀ * (2 * K + Kc * KJ), (hsum.mul_right _).mul_right _,
    fun n s hs => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [termF_zero, norm_zero]; positivity
  obtain ⟨-, hsre, hsS, -⟩ := domD_props A hd1 hs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hen : 0 ≤ eN A α n := (Real.exp_pos _).le
  have hinner : ‖Ap A α V n s + Bp C₀ A α V n s + cS C₀ A s * JmF A α V N n s‖ ≤
      eN A α n * (2 * K + Kc * KJ) := by
    calc _ ≤ ‖Ap A α V n s‖ + ‖Bp C₀ A α V n s‖ + ‖cS C₀ A s‖ * ‖JmF A α V N n s‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ K * eN A α n + K * eN A α n + Kc * (KJ * eN A α n) :=
          add_le_add (add_le_add ((hp n).1.2 s hs) ((hp n).2.1.2 s hs))
            (mul_le_mul (hcS s hsS) (hJ n hn0 s hs) (norm_nonneg _) hKc)
      _ = _ := by ring
  unfold termF
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
  simp only [LSeries.norm_term_eq, hn0, ↓reduceIte, Complex.ofReal_re]
  have hpow : (n : ℝ) ^ (s - 1).re * eN A α n ≤ E₀ / (n : ℝ) ^ σ'' := by
    have e1 : (n : ℝ) ^ (s - 1).re * eN A α n = (n : ℝ) ^ ((s - 1).re + cLine / A.degree) * E₀ := by
      rw [eN_eq A α hn0, ← mul_assoc, ← Real.rpow_add (by linarith)]
    have e2 : E₀ / (n : ℝ) ^ σ'' = (n : ℝ) ^ (-σ'') * E₀ := by
      rw [Real.rpow_neg (by linarith), div_eq_mul_inv, mul_comm]
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn' ?_) (by positivity)
    simp only [Complex.sub_re, Complex.one_re, hσ'']
    linarith
  calc ‖a n‖ * (n : ℝ) ^ (s - 1).re *
        ‖Ap A α V n s + Bp C₀ A α V n s + cS C₀ A s * JmF A α V N n s‖
      ≤ ‖a n‖ * (n : ℝ) ^ (s - 1).re * (eN A α n * (2 * K + Kc * KJ)) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = ‖a n‖ * ((n : ℝ) ^ (s - 1).re * eN A α n) * (2 * K + Kc * KJ) := by ring
    _ ≤ ‖a n‖ * (E₀ / (n : ℝ) ^ σ'') * (2 * K + Kc * KJ) := by gcongr
    _ = ‖a n‖ / (n : ℝ) ^ σ'' * E₀ * (2 * K + Kc * KJ) := by ring

def RF (a : Coeff) (C₀ : ℝ) (A : Archimedean) (V : ℝ) (N : ℕ) (s : ℂ) : ℂ :=
  (1 / (2 * π) : ℂ) * (A.root * (conj (a N) * (N : ℂ) ^ (s - 1) *
    (cS C₀ A s * (wline V ^ (1 - betaS A s) / (Complex.I * A.degree)))))

theorem mem_domD_of {A : Archimedean} (hd1 : 1 < A.degree) {s : ℂ} (hs1 : 1 < s.re)
    (hs2 : s.re < 3 / 2) (hs3 : |s.im| < 1) : s ∈ domD A := by
  have hd : 0 < A.degree := by linarith
  refine ⟨⟨?_, hs2⟩, hs3⟩
  show sZero A - 1 / (4 * A.degree) < s.re
  have : sZero A < 1 := by
    unfold sZero; rw [div_lt_one (by positivity)]; linarith
  have : 0 < 1 / (4 * A.degree) := by positivity
  linarith

theorem twist_decomp {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2) {α : ℝ}
    (hα : 0 < α) {C₀ V K : ℝ} (hC₀ : 0 < C₀) (hV : 1 ≤ V) (hK : 0 ≤ K) (hp : PieceHyp C₀ A α V K)
    {N : ℕ} (hN0 : 0 < N) (hN : (N : ℝ) = nAlpha A α) {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 3 / 2)
    (hs3 : |s.im| < 1) :
    twist a (stdPhase A.degree α).eval s = polyP A g (2 * π * α * Complex.I) s +
      (1 / (2 * π) : ℂ) * (A.root * ∑' n, termF a C₀ A α V N n s) +
        RF a C₀ A V N s / (s - (sZero A : ℂ)) := by
  have hd : 0 < A.degree := by linarith
  have hsD := mem_domD_of hd1 hs1 hs2 hs3
  have hsS : ‖s‖ ≤ 3 := (domD_props A hd1 hsD).2.2.1
  have hβ1 : 1 < (betaS A s).re := by
    simp only [betaS, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.div_re]
    norm_num
    nlinarith
  obtain ⟨u, hu, hub⟩ := termF_bound h hd1 hd2 hC₀ hK hp hN0 hN
  have hsumT : Summable fun n => termF a C₀ A α V N n s :=
    Summable.of_norm_bounded hu fun n => hub n s hsD
  set X := conj (a N) * (N : ℂ) ^ (s - 1) * (cS C₀ A s * Jf A α V N s) with hX
  have hpt : ∀ n, conj (a n) * (n : ℂ) ^ (s - 1) * ∫ t : ℝ, Psi A α 0 n s t =
      termF a C₀ A α V N n s + if n = N then X else 0 := by
    intro n
    rw [split_integral (C₀ := C₀) A hθ hd1 hd2 hα hV n hs1 hs2.le hsS]
    unfold termF JmF
    by_cases hnN : n = N
    · subst hnN; simp only [ite_true, hX]; ring
    · simp only [hnN, ite_false, add_zero]
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      rw [← J_ibp A α hV hβ1 (tauN_ne_zero hd hN0 hN hn0 hnN)]
      rfl
  have hsumI : Summable fun n : ℕ => if n = N then X else 0 :=
    (hasSum_ite_eq N X).summable
  have hJN : Jf A α V N s = wline V ^ (1 - betaS A s) / (Complex.I * (betaS A s - 1)) := by
    unfold Jf
    simp only [En_self hN, mul_one]
    exact J_pole hβ1 hV
  rw [twist_formula h ha hθ hd1 hd2 hα hs1 hs2 hs3, tsum_congr hpt, Summable.tsum_add hsumT hsumI,
    tsum_ite_eq, hX, hJN, betaS_sub_one A hd]
  have hne : s - (sZero A : ℂ) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
    have : sZero A < 1 := by unfold sZero; rw [div_lt_one (by positivity)]; linarith
    linarith
  have hdne : (A.degree : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  unfold RF
  field_simp
  ring

theorem RF_sZero_ne_zero {a : Coeff} {C₀ : ℝ} (hC₀ : 0 < C₀) {A : Archimedean} (hd : 0 < A.degree)
    {V : ℝ} {N : ℕ} (hN0 : 0 < N) (haN : a N ≠ 0) : RF a C₀ A V N (sZero A : ℂ) ≠ 0 := by
  unfold RF
  rw [betaS_sZero A hd, sub_self, Complex.cpow_zero]
  have hroot : A.root ≠ 0 := by
    intro h0; have := A.hr; rw [h0, norm_zero] at this; norm_num at this
  have hconj : conj (a N) ≠ 0 := (map_ne_zero _).mpr haN
  have hNc : (N : ℂ) ^ ((sZero A : ℂ) - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hN0.ne')]; exact Complex.exp_ne_zero _
  have hcS : cS C₀ A (sZero A : ℂ) ≠ 0 := by
    unfold cS; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hC₀.ne') (Complex.exp_ne_zero _)
  have hId : Complex.I * (A.degree : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne')
  have hpi : (1 / (2 * π) : ℂ) ≠ 0 := by
    rw [one_div]; exact inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
  exact mul_ne_zero hpi (mul_ne_zero hroot (mul_ne_zero (mul_ne_zero hconj hNc)
    (mul_ne_zero hcS (div_ne_zero one_ne_zero hId))))

theorem differentiable_RF (a : Coeff) (C₀ : ℝ) (A : Archimedean) (V : ℝ) {N : ℕ} (hN0 : 0 < N) :
    Differentiable ℂ (RF a C₀ A V N) := by
  intro s
  unfold RF
  refine DifferentiableAt.const_mul (DifferentiableAt.const_mul ?_ _) _
  refine DifferentiableAt.mul (DifferentiableAt.const_mul ?_ _) ?_
  · exact (differentiableAt_id.sub_const 1).const_cpow (Or.inl (Nat.cast_ne_zero.mpr hN0.ne'))
  · refine (differentiable_cS C₀ A s).mul (DifferentiableAt.div_const ?_ _)
    exact ((differentiable_betaS A s).const_sub 1).const_cpow (Or.inl (wline_ne_zero V))

theorem convex_domD (A : Archimedean) : Convex ℝ (domD A) := by
  refine ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).inter ?_
  have : {s : ℂ | |s.im| < 1} = Complex.im ⁻¹' Set.Ioo (-1) 1 := by
    ext s; simp [abs_lt]
  rw [this]
  exact (convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm

end Selberg.GapTwo.Std

namespace Selberg.GapTwo

open Selberg Selberg.GapTwo.Std

theorem std_pole {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) (hs : Spec a A α) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s | (A.degree + 1) / (2 * A.degree) - δ < s.re} ∧
      ∀ s : ℂ, 1 < s.re → G s = twist a (stdPhase A.degree α).eval s := by
  rintro ⟨G, hG, hGt⟩
  have hd : 0 < A.degree := by linarith
  obtain ⟨N, hN, haN⟩ := hs
  have hN0 : 0 < N := Nat.pos_of_ne_zero fun h0 => haN (by rw [h0]; simp)
  obtain ⟨C₀, hC₀, V, K, hV, hK, hp⟩ := pieces A hθ hd1 hd2 hα
  obtain ⟨u, hu, hub⟩ := termF_bound h hd1 hd2 hC₀ hK hp hN0 hN
  have hsZ1 : sZero A < 1 := by unfold sZero; rw [div_lt_one (by positivity)]; linarith
  have hq : (0 : ℝ) < 1 / (4 * A.degree) := by positivity
  set T₀ : ℂ → ℂ := fun s => polyP A g (2 * π * α * Complex.I) s +
    (1 / (2 * π) : ℂ) * (A.root * ∑' n, termF a C₀ A α V N n s) with hT₀def
  have hT₀ : DifferentiableOn ℂ T₀ (domD A) := by
    refine DifferentiableOn.add ?_ (DifferentiableOn.const_mul (DifferentiableOn.const_mul ?_ _) _)
    · unfold polyP
      refine DifferentiableOn.fun_sum fun k _ => ?_
      exact (h.entire.comp_differentiableOn (by fun_prop)).const_mul _
    · exact Complex.differentiableOn_tsum_of_summable_norm hu (fun n => termF_diff hp N n)
        (isOpen_domD A) fun n s hs => hub n s hs
  set Ω : Set ℂ := domD A ∩ {s : ℂ | sZero A - δ < s.re} with hΩ
  have hΩo : IsOpen Ω := (isOpen_domD A).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hΩc : IsPreconnected Ω :=
    ((convex_domD A).inter (convex_halfSpace_re_gt _)).isPreconnected
  have hΩG : Ω ⊆ {s : ℂ | (A.degree + 1) / (2 * A.degree) - δ < s.re} := fun s hs => hs.2
  set s₀ : ℂ := (sZero A : ℂ) with hs₀
  set F₁ : ℂ → ℂ := fun s => (s - s₀) * (G s - T₀ s) with hF₁
  have hF₁d : DifferentiableOn ℂ F₁ Ω :=
    (differentiableOn_id.sub_const s₀).mul ((hG.mono hΩG).sub (hT₀.mono fun s hs => hs.1))
  have hF₂d : DifferentiableOn ℂ (RF a C₀ A V N) Ω := (differentiable_RF a C₀ A V hN0).differentiableOn
  have hs₀Ω : s₀ ∈ Ω := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show sZero A - 1 / (4 * A.degree) < s₀.re
      rw [hs₀, Complex.ofReal_re]; linarith
    · show s₀.re < 3 / 2
      rw [hs₀, Complex.ofReal_re]; linarith
    · show |s₀.im| < 1
      rw [hs₀, Complex.ofReal_im, abs_zero]; norm_num
    · show sZero A - δ < s₀.re
      rw [hs₀, Complex.ofReal_re]; linarith
  set s₁ : ℂ := ((5 / 4 : ℝ) : ℂ) with hs₁
  have hs₁Ω : s₁ ∈ Ω := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · show sZero A - 1 / (4 * A.degree) < s₁.re
      rw [hs₁, Complex.ofReal_re]; linarith
    · show s₁.re < 3 / 2
      rw [hs₁, Complex.ofReal_re]; norm_num
    · show |s₁.im| < 1
      rw [hs₁, Complex.ofReal_im, abs_zero]; norm_num
    · show sZero A - δ < s₁.re
      rw [hs₁, Complex.ofReal_re]; linarith
  have hev : F₁ =ᶠ[𝓝 s₁] RF a C₀ A V N := by
    have hO : IsOpen (Ω ∩ {s : ℂ | 1 < s.re}) := hΩo.inter (isOpen_lt continuous_const Complex.continuous_re)
    filter_upwards [hO.mem_nhds ⟨hs₁Ω, show 1 < s₁.re by rw [hs₁, Complex.ofReal_re]; norm_num⟩]
      with s hs
    have hs1 : 1 < s.re := hs.2
    have hs2 : s.re < 3 / 2 := hs.1.1.1.2
    have hs3 : |s.im| < 1 := hs.1.1.2
    have hne : s - s₀ ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      rw [Complex.sub_re, hs₀, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    have hdiff : G s - T₀ s = RF a C₀ A V N s / (s - s₀) := by
      rw [hGt s hs1, twist_decomp h ha hθ hd1 hd2 hα hC₀ hV hK hp hN0 hN hs1 hs2 hs3]
      simp only [hT₀def]
      ring
    show (s - s₀) * (G s - T₀ s) = RF a C₀ A V N s
    rw [hdiff, mul_div_cancel₀ _ hne]
  have heq := (hF₁d.analyticOnNhd hΩo).eqOn_of_preconnected_of_eventuallyEq
    (hF₂d.analyticOnNhd hΩo) hΩc hs₁Ω hev hs₀Ω
  simp only [hF₁, sub_self, zero_mul] at heq
  exact RF_sZero_ne_zero hC₀ hd hN0 haN heq.symm

end Selberg.GapTwo

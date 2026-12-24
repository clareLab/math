module

public import SelbergOrthogonality.GapTwo.StdSmooth
public import SelbergOrthogonality.GapTwo.StdBound
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

def domF (η B : ℝ) (t : ℝ) : ℝ := (1 + |t|) ^ (-(1 + η)) + (1 + |t|) ^ B * Real.exp (-(π / 2 * |t|))

theorem integrable_domF {η B : ℝ} (hη : 0 < η) : Integrable (domF η B) := by
  refine Integrable.add ?_ (std_integrable_poly_exp (B := B) (by positivity))
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + η)
    (by rw [Module.finrank_self]; push_cast; linarith)
  simpa [Real.norm_eq_abs] using h

theorem domF_nonneg (η B t : ℝ) : 0 ≤ domF η B t := by unfold domF; positivity

theorem norm_wline_ge (t : ℝ) : (1 + |t|) / 2 ≤ ‖wline t‖ := by
  have h1 := one_le_norm_wline t
  have h2 := abs_le_norm_wline t
  linarith

theorem phi_dom (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) (S : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ s : ℂ, ‖s‖ ≤ S → s.re ≤ 3 / 2 → 1 + η ≤ (betaS A s).re →
      ∀ t : ℝ, ‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0) ≤ M * domF η B t := by
  obtain ⟨C₀, hC₀, hb⟩ := phi_bounds A hθ hd hd2 hα
  obtain ⟨V, M, B, hV, hM, hB, h⟩ := hb S
  set M' := M * Real.exp (π / 2 * V) * (1 + V) ^ (1 + η) + 2 * M * 2 ^ (1 + η) + M with hM'
  refine ⟨M', B, by positivity, hB, fun s hs hsre hβ t => ?_⟩
  obtain ⟨hmid, hlow, hup, hc⟩ := h s hs hsre
  have hdom1 : 0 ≤ (1 + |t|) ^ (-(1 + η)) := by positivity
  have hdom2 : 0 ≤ (1 + |t|) ^ B * Real.exp (-(π / 2 * |t|)) := by positivity
  rcases le_or_gt |t| V with htV | htV
  · have h1 := hmid t htV
    have h2 : Real.exp (π / 2 * max (-t) 0) ≤ Real.exp (π / 2 * V) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact max_le (by linarith [neg_abs_le t, le_abs_self t]) (by linarith)
    have h3 : 1 ≤ (1 + V) ^ (1 + η) * (1 + |t|) ^ (-(1 + η)) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    calc ‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0) ≤ M * Real.exp (π / 2 * V) :=
          mul_le_mul h1 h2 (by positivity) hM
      _ ≤ M * Real.exp (π / 2 * V) * ((1 + V) ^ (1 + η) * (1 + |t|) ^ (-(1 + η))) :=
          le_mul_of_one_le_right (by positivity) h3
      _ ≤ M' * domF η B t := by
          unfold domF
          rw [hM']
          nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M * 2 ^ (1 + η) + M) hdom1,
            mul_nonneg (by positivity : (0 : ℝ) ≤ M') hdom2]
  · rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at htV; linarith) with htn | htp
    · have htV' : t ≤ -V := by rw [abs_of_neg htn] at htV; linarith
      have h1 := hlow t htV'
      have he : Real.exp (-(π * |t|)) * Real.exp (π / 2 * max (-t) 0) = Real.exp (-(π / 2 * |t|)) := by
        rw [← Real.exp_add, max_eq_left (by linarith), abs_of_neg htn]; ring_nf
      calc ‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0)
          ≤ M * Real.exp (-(π * |t|)) * (1 + |t|) ^ B * Real.exp (π / 2 * max (-t) 0) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = M * ((1 + |t|) ^ B * Real.exp (-(π / 2 * |t|))) := by rw [← he]; ring
        _ ≤ M' * domF η B t := by
            unfold domF
            rw [hM']
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ M * Real.exp (π / 2 * V) *
              (1 + V) ^ (1 + η) + 2 * M * 2 ^ (1 + η)) hdom2,
              mul_nonneg (by positivity : (0 : ℝ) ≤ M') hdom1]
    · have htV' : V ≤ t := by rw [abs_of_pos htp] at htV; linarith
      have hmax : max (-t) 0 = 0 := max_eq_right (by linarith)
      rw [hmax, mul_zero, Real.exp_zero, mul_one]
      have hw1 := one_le_norm_wline t
      have hwpos : 0 < ‖wline t‖ := by linarith
      have h1 := hup t htV'
      have h2 := hc t
      have h3 : ‖PhiK A α s (wline t)‖ ≤ 2 * M * ‖wline t‖ ^ (-(betaS A s).re) := by
        have e : ‖wline t‖ ^ (-(betaS A s).re - 1) ≤ ‖wline t‖ ^ (-(betaS A s).re) :=
          Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
        calc ‖PhiK A α s (wline t)‖ ≤ ‖PhiK A α s (wline t) - cS C₀ A s * wline t ^ (-betaS A s)‖ +
              ‖cS C₀ A s * wline t ^ (-betaS A s)‖ := norm_le_norm_sub_add _ _
          _ ≤ M * ‖wline t‖ ^ (-(betaS A s).re - 1) + M * ‖wline t‖ ^ (-(betaS A s).re) :=
              add_le_add h1 h2
          _ ≤ 2 * M * ‖wline t‖ ^ (-(betaS A s).re) := by nlinarith [mul_le_mul_of_nonneg_left e hM]
      have h4 : ‖wline t‖ ^ (-(betaS A s).re) ≤ ‖wline t‖ ^ (-(1 + η)) :=
        Real.rpow_le_rpow_of_exponent_le hw1 (by linarith)
      have h5 : ‖wline t‖ ^ (-(1 + η)) ≤ 2 ^ (1 + η) * (1 + |t|) ^ (-(1 + η)) := by
        have hge := norm_wline_ge t
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
          le_div_iff₀ (by positivity)]
        rw [inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hwpos _)]
        have : (1 + |t|) ^ (1 + η) ≤ (2 * ‖wline t‖) ^ (1 + η) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        rw [Real.mul_rpow (by norm_num) hwpos.le] at this
        linarith
      calc ‖PhiK A α s (wline t)‖ ≤ 2 * M * (2 ^ (1 + η) * (1 + |t|) ^ (-(1 + η))) :=
            h3.trans (mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity))
        _ ≤ M' * domF η B t := by
            unfold domF
            rw [hM']
            nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ M * Real.exp (π / 2 * V) *
              (1 + V) ^ (1 + η) + M) hdom1, mul_nonneg (by positivity : (0 : ℝ) ≤ M') hdom2]

def rho (A : Archimedean) (α : ℝ) (n : ℕ) : ℝ := Real.log n - Real.log (nAlpha A α)

def Lal (α : ℝ) : ℂ := Complex.log (2 * π * α * Complex.I)

def Psi (A : Archimedean) (α : ℝ) (Δ : ℂ) (n : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  PhiK A α s (wline t) * Complex.exp (-(wline t * Δ)) *
    Complex.exp (wline t / A.degree * rho A α n)

theorem psi_eq {A : Archimedean} {α : ℝ} {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (s : ℂ) (t : ℝ) :
    z ^ (-wline t) * Complex.Gamma (wline t) * ((n : ℂ) ^ (wline t / A.degree) *
      Rt A (s + wline t / A.degree)) = Psi A α (Complex.log z - Lal α) n s t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have key : ∀ (G R a b c e : ℂ), G * Complex.exp a * Complex.exp b * R * Complex.exp c *
      Complex.exp e = G * R * Complex.exp (a + b + c + e) := by
    intros; rw [Complex.exp_add, Complex.exp_add, Complex.exp_add]; ring
  unfold Psi PhiK rho
  rw [key, Complex.cpow_def_of_ne_zero hz, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hn'.le]
  have e2 : Complex.exp (Complex.log z * -wline t) * Complex.Gamma (wline t) *
      (Complex.exp ((Real.log n : ℂ) * (wline t / A.degree)) * Rt A (s + wline t / A.degree)) =
      Complex.Gamma (wline t) * Rt A (s + wline t / A.degree) *
        Complex.exp (Complex.log z * -wline t + (Real.log n : ℂ) * (wline t / A.degree)) := by
    rw [Complex.exp_add]; ring
  rw [e2]
  congr 2
  unfold Lal
  push_cast
  ring

theorem norm_exp_delta_le {α : ℝ} (hα : 0 < α) {z : ℂ} (hz : 0 < z.re) (hzi : 0 < z.im) (t : ℝ) :
    ‖Complex.exp (-(wline t * (Complex.log z - Lal α)))‖ ≤
      (‖z‖ / (2 * π * α)) ^ (9 / 2 : ℝ) * Real.exp (π / 2 * max (-t) 0) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hL : Lal α = Real.log (2 * π * α) + π / 2 * Complex.I := log_two_pi_alpha_I hα
  have harg1 : 0 < z.arg := by
    rw [Complex.arg_of_re_nonneg hz.le]
    exact Real.arcsin_pos.mpr (div_pos hzi hzn)
  have harg2 : z.arg < π / 2 := by
    have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    exact lt_of_le_of_lt (le_abs_self _) this
  rw [Complex.norm_exp, hL]
  have hre : (-(wline t * (Complex.log z - (Real.log (2 * π * α) + π / 2 * Complex.I)))).re =
      9 / 2 * (Real.log ‖z‖ - Real.log (2 * π * α)) + t * (z.arg - π / 2) := by
    simp [wline, cLine, Complex.mul_re, Complex.log_re, Complex.log_im]
    ring
  rw [hre, Real.exp_add]
  have h1 : Real.exp (9 / 2 * (Real.log ‖z‖ - Real.log (2 * π * α))) = (‖z‖ / (2 * π * α)) ^ (9 / 2 : ℝ) := by
    rw [← Real.log_div hzn.ne' (by positivity), ← Real.log_rpow (by positivity),
      Real.exp_log (by positivity)]
  rw [h1]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rcases le_or_gt 0 t with ht | ht
  · rw [max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith)]; nlinarith

theorem continuous_phi_t (A : Archimedean) (hd : 0 < A.degree) (hd2 : A.degree < 2) (α : ℝ)
    {s : ℂ} (hs : s.re ≤ 3 / 2) : Continuous fun t : ℝ => PhiK A α s (wline t) := by
  exact (continuousOn_phi A hd hd2 α).comp_continuous (f := fun t : ℝ => (s, t)) (by fun_prop)
    (fun t => hs)

theorem continuous_psi_t (A : Archimedean) (hd : 0 < A.degree) (hd2 : A.degree < 2) (α : ℝ)
    (Δ : ℂ) (n : ℕ) {s : ℂ} (hs : s.re ≤ 3 / 2) : Continuous (Psi A α Δ n s) := by
  unfold Psi
  refine Continuous.mul (Continuous.mul (continuous_phi_t A hd hd2 α hs) ?_) ?_ <;>
    (unfold wline; fun_prop)

theorem norm_psi_le (A : Archimedean) {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 0 < z.re) (hzi : 0 < z.im) (n : ℕ) (s : ℂ) (t : ℝ) :
    ‖Psi A α (Complex.log z - Lal α) n s t‖ ≤
      ‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0) *
        ((‖z‖ / (2 * π * α)) ^ (9 / 2 : ℝ) * Real.exp (cLine / A.degree * rho A α n)) := by
  unfold Psi
  rw [norm_mul, norm_mul]
  have h1 := norm_exp_delta_le hα hz hzi t
  have h2 : ‖Complex.exp (wline t / A.degree * rho A α n)‖ = Real.exp (cLine / A.degree * rho A α n) := by
    rw [Complex.norm_exp]
    congr 1
    rw [show wline t / A.degree * rho A α n = ((cLine / A.degree * rho A α n : ℝ) : ℂ) +
      ((t / A.degree * rho A α n : ℝ) : ℂ) * Complex.I by unfold wline; push_cast; ring]
    simp
  rw [h2]
  calc ‖PhiK A α s (wline t)‖ * ‖Complex.exp (-(wline t * (Complex.log z - Lal α)))‖ *
        Real.exp (cLine / A.degree * rho A α n)
      ≤ ‖PhiK A α s (wline t)‖ * ((‖z‖ / (2 * π * α)) ^ (9 / 2 : ℝ) * Real.exp (π / 2 * max (-t) 0)) *
          Real.exp (cLine / A.degree * rho A α n) := by gcongr
    _ = _ := by ring

theorem exp_rho_eq (A : Archimedean) {α : ℝ} {n : ℕ} (hn : n ≠ 0) (c : ℝ) :
    Real.exp (c * rho A α n) = (n : ℝ) ^ c * Real.exp (-(c * Real.log (nAlpha A α))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold rho
  rw [Real.rpow_def_of_pos hn', ← Real.exp_add]
  ring_nf

theorem fe_expand {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2) {α : ℝ} (hα : 0 < α) {z : ℂ}
    (hz : 0 < z.re) (hzi : 0 < z.im) {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re ≤ 3 / 2) (hsS : ‖s‖ ≤ 3) :
    ∫ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) * g (s + wline t / A.degree) =
      A.root * ∑' n : ℕ, conj (a n) * (n : ℂ) ^ (s - 1) *
        ∫ t : ℝ, Psi A α (Complex.log z - Lal α) n s t := by
  have hd : 0 < A.degree := by linarith
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  set Δ := Complex.log z - Lal α with hΔ
  set F : ℕ → ℝ → ℂ := fun n t => conj (a n) * (n : ℂ) ^ (s - 1) * Psi A α Δ n s t with hF
  have hη : 0 < (A.degree - 1) / 2 := by linarith
  obtain ⟨M, B, hM, hB, hdom⟩ := phi_dom A hθ hd hd2 hα 3 hη
  have hβ : 1 + (A.degree - 1) / 2 ≤ (betaS A s).re := by
    simp only [betaS, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.div_re]
    norm_num
    nlinarith
  set Cz := (‖z‖ / (2 * π * α)) ^ (9 / 2 : ℝ) with hCz
  set σ' : ℝ := 1 - s.re - cLine / A.degree with hσ'
  have hσ'1 : 1 < σ' := by
    rw [hσ', cLine]
    have : 9 / 4 < 9 / 2 / A.degree := by rw [lt_div_iff₀ hd]; nlinarith
    have e : -9 / 2 / A.degree = -(9 / 2 / A.degree) := by ring
    rw [e]; linarith
  have hsum := summable_norm_term h (s := (σ' : ℂ)) (by rw [Complex.ofReal_re]; exact hσ'1)
  have hdomI : Integrable fun t => M * domF ((A.degree - 1) / 2) B t :=
    (integrable_domF (B := B) hη).const_mul M
  have hnormF : ∀ n t, ‖F n t‖ ≤ ‖LSeries.term a σ' n‖ *
      (Cz * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) * (M * domF ((A.degree - 1) / 2) B t) := by
    intro n t
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hp := norm_psi_le A hα hz hzi n s t
    have hd' := hdom s hsS hs2 hβ t
    rw [exp_rho_eq A hn] at hp
    simp only [LSeries.norm_term_eq, hn, ↓reduceIte, Complex.ofReal_re]
    have e : (n : ℝ) ^ (s - 1).re * (n : ℝ) ^ (cLine / A.degree) = 1 / (n : ℝ) ^ σ' := by
      rw [← Real.rpow_add hn', hσ', one_div, ← Real.rpow_neg hn'.le]
      congr 1; simp only [Complex.sub_re, Complex.one_re]; ring
    calc ‖a n‖ * (n : ℝ) ^ (s - 1).re * ‖Psi A α Δ n s t‖
        ≤ ‖a n‖ * (n : ℝ) ^ (s - 1).re * (‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0) *
            (Cz * ((n : ℝ) ^ (cLine / A.degree) *
              Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))))) := by gcongr
      _ = ‖a n‖ * ((n : ℝ) ^ (s - 1).re * (n : ℝ) ^ (cLine / A.degree)) *
            (Cz * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) *
              (‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0)) := by ring
      _ ≤ ‖a n‖ * ((n : ℝ) ^ (s - 1).re * (n : ℝ) ^ (cLine / A.degree)) *
            (Cz * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) *
              (M * domF ((A.degree - 1) / 2) B t) := by gcongr
      _ = _ := by rw [e]; ring
  have hint : ∀ n, Integrable (F n) := by
    intro n
    refine (hdomI.const_mul (‖LSeries.term a σ' n‖ * (Cz * Real.exp (-(cLine / A.degree *
      Real.log (nAlpha A α)))))).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (continuous_const.mul (continuous_psi_t A hd hd2 α Δ n hs2)).aestronglyMeasurable
    · exact hnormF n t
  have hsumI : Summable fun n => ∫ t, ‖F n t‖ := by
    have hb : ∀ n, ∫ t, ‖F n t‖ ≤ ‖LSeries.term a σ' n‖ *
        (Cz * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) *
          ∫ t, M * domF ((A.degree - 1) / 2) B t := by
      intro n
      rw [← integral_const_mul]
      exact integral_mono (hint n).norm (hdomI.const_mul _) fun t => hnormF n t
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) hb ?_
    exact (hsum.mul_right _).mul_right _
  have hpt : ∀ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) * g (s + wline t / A.degree) =
      A.root * ∑' n, F n t := by
    intro t
    set u := s + wline t / A.degree with hu
    have hure : u.re < 1 := by
      rw [hu, re_add_wline, cLine]
      have : 0 < 9 / 2 / A.degree := by positivity
      have e : -9 / 2 / A.degree = -(9 / 2 / A.degree) := by ring
      rw [e]
      have : 9 / 4 < 9 / 2 / A.degree := by rw [lt_div_iff₀ hd]; nlinarith
      linarith
    have hser := (Continuation.conjC h).series (1 - u) (by
      rw [Complex.sub_re, Complex.one_re, hu, re_add_wline]
      have := hσ'1; rw [hσ'] at this; linarith)
    simp only [pow_zero, div_one] at hser
    rw [fe_ext h hure]
    have hgb : gbar g (1 - u) = ∑' n, LSeries.term (conjCoeff a) (1 - u) n := by
      have := hser.LSeries_eq
      unfold LSeries at this
      rw [gbar, ← this]
    rw [hgb, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [hF]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, ← psi_eq hz0 hn s t]
    have hconj : (conjCoeff a) n = conj (a n) := rfl
    rw [hconj]
    have e1 : (1 : ℂ) / (n : ℂ) ^ (1 - u) = (n : ℂ) ^ (s - 1) * (n : ℂ) ^ (wline t / A.degree) := by
      rw [← Complex.cpow_add _ _ hnc, one_div, ← Complex.cpow_neg, hu]
      congr 1; ring
    rw [div_eq_mul_one_div, e1]
    ring
  rw [show (fun t : ℝ => z ^ (-wline t) * Complex.Gamma (wline t) * g (s + wline t / A.degree)) =
    fun t => A.root * ∑' n, F n t from funext hpt]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hint hsumI]
  congr 1
  refine tsum_congr fun n => ?_
  simp only [hF]
  rw [integral_const_mul]

def zEps (α ε : ℝ) : ℂ := (ε : ℂ) + 2 * π * α * Complex.I

theorem zEps_re (α ε : ℝ) : (zEps α ε).re = ε := by simp [zEps]

theorem zEps_im (α ε : ℝ) : (zEps α ε).im = 2 * π * α := by simp [zEps]

theorem tendsto_zEps (α : ℝ) : Tendsto (zEps α) (𝓝[>] 0) (𝓝 (2 * π * α * Complex.I)) := by
  have h : Tendsto (fun ε : ℝ => (ε : ℂ) + 2 * π * α * Complex.I) (𝓝 0) (𝓝 ((0 : ℝ) + 2 * π * α * Complex.I)) :=
    ((Complex.continuous_ofReal.add continuous_const).tendsto 0)
  rw [Complex.ofReal_zero, zero_add] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem norm_zEps_le {α : ℝ} (hα : 0 < α) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    ‖zEps α ε‖ ≤ 2 * π * α + 1 := by
  unfold zEps
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have : ‖(2 * π * α * Complex.I : ℂ)‖ = 2 * π * α := by
    rw [norm_mul, Complex.norm_I, mul_one]
    rw [show (2 * π * α : ℂ) = ((2 * π * α : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith

theorem twist_eq_smTw {a : Coeff} (A : Archimedean) (α : ℝ) (s : ℂ) :
    twist a (stdPhase A.degree α).eval s = smTw a A (2 * π * α * Complex.I) s := by
  unfold twist smTw
  congr 1
  funext n
  congr 2
  unfold stdPhase Phase.eval rd
  rw [Finsupp.sum_single_index (by simp)]
  push_cast
  ring

theorem tendsto_smTw {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (α : ℝ) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun ε => smTw a A (zEps α ε) s) (𝓝[>] 0) (𝓝 (smTw a A (2 * π * α * Complex.I) s)) := by
  unfold smTw LSeries
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => ‖LSeries.term a s n‖)
    (summable_norm_term h hs) (fun n => ?_) ?_
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn]
    refine Tendsto.div_const (Tendsto.const_mul _ ?_) _
    exact (Complex.continuous_exp.tendsto _).comp (((tendsto_zEps α).mul_const _).neg)
  · filter_upwards [self_mem_nhdsWithin] with ε hε n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_exp]
    have : (-(zEps α ε * (rd A n : ℂ))).re ≤ 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, zEps_re, neg_nonpos]
      exact mul_nonneg (le_of_lt hε) (rd_pos A hn).le
    have h1 := Real.exp_le_one_iff.mpr this
    gcongr
    calc ‖a n‖ * Real.exp _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖a n‖ := mul_one _

theorem delta_tendsto {α : ℝ} (hα : 0 < α) :
    Tendsto (fun ε => Complex.log (zEps α ε) - Lal α) (𝓝[>] 0) (𝓝 0) := by
  have hslit : (2 * π * α * Complex.I : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right
    simp; positivity
  have h := ((continuousAt_clog hslit).tendsto.comp (tendsto_zEps α)).sub_const (Lal α)
  unfold Lal at h ⊢
  rwa [sub_self] at h

theorem psi_zero (A : Archimedean) (α : ℝ) (n : ℕ) (s : ℂ) (t : ℝ) :
    Psi A α 0 n s t = PhiK A α s (wline t) * Complex.exp (wline t / A.degree * rho A α n) := by
  simp [Psi]

theorem tendsto_psi_sum {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2) {α : ℝ} (hα : 0 < α) {s : ℂ}
    (hs1 : 1 < s.re) (hs2 : s.re ≤ 3 / 2) (hsS : ‖s‖ ≤ 3) :
    Tendsto (fun ε => ∑' n : ℕ, conj (a n) * (n : ℂ) ^ (s - 1) *
        ∫ t : ℝ, Psi A α (Complex.log (zEps α ε) - Lal α) n s t) (𝓝[>] 0)
      (𝓝 (∑' n : ℕ, conj (a n) * (n : ℂ) ^ (s - 1) * ∫ t : ℝ, Psi A α 0 n s t)) := by
  have hd : 0 < A.degree := by linarith
  have hη : 0 < (A.degree - 1) / 2 := by linarith
  obtain ⟨M, B, hM, hB, hdom⟩ := phi_dom A hθ hd hd2 hα 3 hη
  have hβ : 1 + (A.degree - 1) / 2 ≤ (betaS A s).re := by
    simp only [betaS, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.div_re]
    norm_num
    nlinarith
  set Cm := ((2 * π * α + 1) / (2 * π * α)) ^ (9 / 2 : ℝ) with hCm
  set σ' : ℝ := 1 - s.re - cLine / A.degree with hσ'
  have hσ'1 : 1 < σ' := by
    rw [hσ', cLine]
    have : 9 / 4 < 9 / 2 / A.degree := by rw [lt_div_iff₀ hd]; nlinarith
    have e : -9 / 2 / A.degree = -(9 / 2 / A.degree) := by ring
    rw [e]; linarith
  have hsum := summable_norm_term h (s := (σ' : ℂ)) (by rw [Complex.ofReal_re]; exact hσ'1)
  have hdomI : Integrable fun t => M * domF ((A.degree - 1) / 2) B t :=
    (integrable_domF (B := B) hη).const_mul M
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)] with ε h0 h1
    exact ⟨h0, h1⟩
  have hpsi : ∀ ε, 0 < ε → ε ≤ 1 → ∀ n t, ‖Psi A α (Complex.log (zEps α ε) - Lal α) n s t‖ ≤
      Cm * Real.exp (cLine / A.degree * rho A α n) * (M * domF ((A.degree - 1) / 2) B t) := by
    intro ε h0 h1 n t
    have hzr : 0 < (zEps α ε).re := by rw [zEps_re]; exact h0
    have hzi : 0 < (zEps α ε).im := by rw [zEps_im]; positivity
    refine (norm_psi_le A hα hzr hzi n s t).trans ?_
    have hc : (‖zEps α ε‖ / (2 * π * α)) ^ (9 / 2 : ℝ) ≤ Cm :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (norm_zEps_le hα h0 h1)
        (by positivity)) (by norm_num)
    calc ‖PhiK A α s (wline t)‖ * Real.exp (π / 2 * max (-t) 0) *
          ((‖zEps α ε‖ / (2 * π * α)) ^ (9 / 2 : ℝ) * Real.exp (cLine / A.degree * rho A α n))
        ≤ (M * domF ((A.degree - 1) / 2) B t) * (Cm * Real.exp (cLine / A.degree * rho A α n)) :=
          mul_le_mul (hdom s hsS hs2 hβ t) (mul_le_mul_of_nonneg_right hc (by positivity))
            (by positivity) (mul_nonneg hM (domF_nonneg _ _ _))
      _ = _ := by ring
  have hpt : ∀ n t, Tendsto (fun ε => Psi A α (Complex.log (zEps α ε) - Lal α) n s t) (𝓝[>] 0)
      (𝓝 (Psi A α 0 n s t)) := by
    intro n t
    have h1 : Tendsto (fun ε => Complex.exp (-(wline t * (Complex.log (zEps α ε) - Lal α))))
        (𝓝[>] 0) (𝓝 (Complex.exp (-(wline t * 0)))) :=
      (Complex.continuous_exp.tendsto _).comp ((tendsto_const_nhds.mul (delta_tendsto hα)).neg)
    exact (tendsto_const_nhds.mul h1).mul tendsto_const_nhds
  have hpsi0 : ∀ n t, ‖Psi A α 0 n s t‖ ≤
      Cm * Real.exp (cLine / A.degree * rho A α n) * (M * domF ((A.degree - 1) / 2) B t) := by
    intro n t
    have hlim : Tendsto (fun ε => ‖Psi A α (Complex.log (zEps α ε) - Lal α) n s t‖) (𝓝[>] 0)
        (𝓝 ‖Psi A α 0 n s t‖) := (hpt n t).norm
    exact le_of_tendsto hlim (by
      filter_upwards [hev] with ε hε
      exact hpsi ε hε.1 hε.2 n t)
  have hInt : ∀ n, Tendsto (fun ε => ∫ t : ℝ, Psi A α (Complex.log (zEps α ε) - Lal α) n s t)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, Psi A α 0 n s t)) := by
    intro n
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => Cm * Real.exp (cLine / A.degree * rho A α n) * (M * domF ((A.degree - 1) / 2) B t))
      (Eventually.of_forall fun ε => (continuous_psi_t A hd hd2 α _ n hs2 |> fun h =>
        h.aestronglyMeasurable))
      (by filter_upwards [hev] with ε hε; exact Eventually.of_forall fun t => hpsi ε hε.1 hε.2 n t)
      (hdomI.const_mul _) (Eventually.of_forall fun t => hpt n t)
  have hbound : ∀ ε, 0 < ε → ε ≤ 1 → ∀ n, ‖conj (a n) * (n : ℂ) ^ (s - 1) *
      ∫ t : ℝ, Psi A α (Complex.log (zEps α ε) - Lal α) n s t‖ ≤
        ‖LSeries.term a σ' n‖ * (Cm * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) *
          ∫ t, M * domF ((A.degree - 1) / 2) B t := by
    intro ε h0 h1 n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hI : ‖∫ t : ℝ, Psi A α (Complex.log (zEps α ε) - Lal α) n s t‖ ≤
        Cm * Real.exp (cLine / A.degree * rho A α n) * ∫ t, M * domF ((A.degree - 1) / 2) B t := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_const_mul]
      have hi : Integrable (Psi A α (Complex.log (zEps α ε) - Lal α) n s) :=
        (hdomI.const_mul _).mono' (continuous_psi_t A hd hd2 α _ n hs2).aestronglyMeasurable
          (Eventually.of_forall fun t => hpsi ε h0 h1 n t)
      exact integral_mono hi.norm (hdomI.const_mul _) fun t => hpsi ε h0 h1 n t
    rw [exp_rho_eq A hn] at hI
    simp only [LSeries.norm_term_eq, hn, ↓reduceIte, Complex.ofReal_re]
    have e : (n : ℝ) ^ (s - 1).re * (n : ℝ) ^ (cLine / A.degree) = 1 / (n : ℝ) ^ σ' := by
      rw [← Real.rpow_add hn', hσ', one_div, ← Real.rpow_neg hn'.le]
      congr 1; simp only [Complex.sub_re, Complex.one_re]; ring
    calc ‖a n‖ * (n : ℝ) ^ (s - 1).re * ‖∫ t : ℝ, Psi A α (Complex.log (zEps α ε) - Lal α) n s t‖
        ≤ ‖a n‖ * (n : ℝ) ^ (s - 1).re * (Cm * ((n : ℝ) ^ (cLine / A.degree) *
            Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) *
              ∫ t, M * domF ((A.degree - 1) / 2) B t) := by gcongr
      _ = ‖a n‖ * ((n : ℝ) ^ (s - 1).re * (n : ℝ) ^ (cLine / A.degree)) *
            (Cm * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) *
              ∫ t, M * domF ((A.degree - 1) / 2) B t := by ring
      _ = _ := by rw [e]; ring
  have hsb : Summable fun n => ‖LSeries.term a σ' n‖ *
      (Cm * Real.exp (-(cLine / A.degree * Real.log (nAlpha A α)))) *
        ∫ t, M * domF ((A.degree - 1) / 2) B t := (hsum.mul_right _).mul_right _
  refine tendsto_tsum_of_dominated_convergence hsb (fun n => (hInt n).const_mul _) ?_
  filter_upwards [hev] with ε hε n
  exact hbound ε hε.1 hε.2 n

def polyP (A : Archimedean) (g : ℂ → ℂ) (z s : ℂ) : ℂ :=
  ∑ k ∈ range 5, (-z) ^ k / (k.factorial : ℂ) * g (s - k / A.degree)

theorem twist_formula {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2) {α : ℝ}
    (hα : 0 < α) {s : ℂ} (hs1 : 1 < s.re) (hs2 : s.re < 3 / 2) (hs3 : |s.im| < 1) :
    twist a (stdPhase A.degree α).eval s = polyP A g (2 * π * α * Complex.I) s +
      (1 / (2 * π) : ℂ) * (A.root * ∑' n : ℕ, conj (a n) * (n : ℂ) ^ (s - 1) *
        ∫ t : ℝ, Psi A α 0 n s t) := by
  have hd : 0 < A.degree := by linarith
  have hB : s ∈ boxS A := by
    refine ⟨⟨hs1, ?_⟩, hs3⟩
    show s.re < 2 + 5 / A.degree
    have : 0 < 5 / A.degree := by positivity
    linarith
  have hsS : ‖s‖ ≤ 3 := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at this
    linarith
  have heq : ∀ ε : ℝ, 0 < ε → smTw a A (zEps α ε) s = polyP A g (zEps α ε) s +
      (1 / (2 * π) : ℂ) * (A.root * ∑' n : ℕ, conj (a n) * (n : ℂ) ^ (s - 1) *
        ∫ t : ℝ, Psi A α (Complex.log (zEps α ε) - Lal α) n s t) := by
    intro ε hε
    have hzr : 0 < (zEps α ε).re := by rw [zEps_re]; exact hε
    have hzi : 0 < (zEps α ε).im := by rw [zEps_im]; positivity
    rw [smooth_box h ha hd1 hzr hB, fe_expand h hθ hd1 hd2 hα hzr hzi hs1 hs2.le hsS]
    rfl
  have hL := tendsto_smTw h α hs1
  rw [← twist_eq_smTw] at hL
  have hR : Tendsto (fun ε => polyP A g (zEps α ε) s +
      (1 / (2 * π) : ℂ) * (A.root * ∑' n : ℕ, conj (a n) * (n : ℂ) ^ (s - 1) *
        ∫ t : ℝ, Psi A α (Complex.log (zEps α ε) - Lal α) n s t)) (𝓝[>] 0)
      (𝓝 (polyP A g (2 * π * α * Complex.I) s + (1 / (2 * π) : ℂ) * (A.root *
        ∑' n : ℕ, conj (a n) * (n : ℂ) ^ (s - 1) * ∫ t : ℝ, Psi A α 0 n s t))) := by
    refine Tendsto.add ?_ ((tendsto_psi_sum h hθ hd1 hd2 hα hs1 hs2.le hsS).const_mul _ |>.const_mul _)
    unfold polyP
    refine tendsto_finsetSum _ fun k _ => ?_
    exact (((tendsto_zEps α).neg.pow k).div_const _).mul_const _
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (heq ε hε).symm

end Selberg.GapTwo.Std

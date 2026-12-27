module

public import SelbergOrthogonality.GapTwo.StdMellin
public import SelbergOrthogonality.GapTwo.StdFE
public import SelbergOrthogonality.OscillationStrip

@[expose] public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

def rd (A : Archimedean) (n : ℕ) : ℝ := (n : ℝ) ^ (1 / A.degree)

def smTw (a : Coeff) (A : Archimedean) (z : ℂ) : ℂ → ℂ :=
  LSeries fun n => a n * Complex.exp (-(z * (rd A n : ℂ)))

theorem rd_pos (A : Archimedean) {n : ℕ} (hn : n ≠ 0) : 0 < rd A n :=
  Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _

theorem rd_cpow (A : Archimedean) {n : ℕ} (hn : n ≠ 0) (x : ℂ) :
    ((rd A n : ℝ) : ℂ) ^ x = (n : ℂ) ^ (x / A.degree) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (rd_pos A hn).ne'),
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← Complex.ofReal_log (rd_pos A hn).le,
    rd, Real.log_rpow hn', ← Complex.ofReal_natCast, ← Complex.ofReal_log hn'.le]
  push_cast
  ring_nf

theorem summable_norm_term {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) {s : ℂ} (hs : 1 < s.re) :
    Summable fun n => ‖LSeries.term a s n‖ :=
  summable_norm_iff.mpr (h.series s hs).LSeriesSummable

theorem norm_term_eq_re (f : ℕ → ℂ) (s s' : ℂ) (h : s.re = s'.re) (n : ℕ) :
    ‖LSeries.term f s n‖ = ‖LSeries.term f s' n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, h]

theorem norm_cpow_neg_wline_le {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    ‖z ^ (-wline t)‖ ≤ ‖z‖ ^ (9 / 2 : ℝ) * Real.exp (|z.arg| * |t|) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  rw [Complex.norm_cpow_of_ne_zero hz0]
  have hre : (-wline t).re = 9 / 2 := by rw [Complex.neg_re, wline_re, cLine]; norm_num
  have him : (-wline t).im = -t := by rw [Complex.neg_im, wline_im]
  rw [hre, him, div_eq_mul_inv, ← Real.exp_neg]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [mul_neg, neg_neg, ← abs_mul]
  exact le_abs_self _

theorem integrable_cpow_gamma {z : ℂ} (hz : 0 < z.re) :
    Integrable fun t : ℝ => z ^ (-wline t) * Complex.Gamma (wline t) := by
  obtain ⟨K, hK, hb⟩ := gamma_line_bound
  have harg : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  refine ((std_integrable_exp_neg_abs (c := π / 2 - |z.arg|) (by linarith)).const_mul
    (‖z‖ ^ (9 / 2 : ℝ) * K)).mono' ?_ (Eventually.of_forall fun t => ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ continuous_gamma_wline)
    exact (show Continuous (fun t : ℝ => -wline t) by unfold wline; fun_prop).const_cpow (Or.inl hz0)
  · rw [norm_mul]
    calc ‖z ^ (-wline t)‖ * ‖Complex.Gamma (wline t)‖
        ≤ (‖z‖ ^ (9 / 2 : ℝ) * Real.exp (|z.arg| * |t|)) * (K * Real.exp (-(π / 2 * |t|))) :=
          mul_le_mul (norm_cpow_neg_wline_le hz t) (hb t) (norm_nonneg _) (by positivity)
      _ = ‖z‖ ^ (9 / 2 : ℝ) * K * Real.exp (-((π / 2 - |z.arg|) * |t|)) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf

theorem term_identity {a : Coeff} (A : Archimedean) {z : ℂ} (hz : 0 < z.re)
    (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => a n * Complex.exp (-(z * (rd A n : ℂ)))) s n =
      ∑ k ∈ range 5, (-z) ^ k / (k.factorial : ℂ) * LSeries.term a (s - k / A.degree) n +
        (1 / (2 * π) : ℂ) * ∫ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) *
          LSeries.term a (s + wline t / A.degree) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hy : 0 < (z * (rd A n : ℂ)).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos hz (rd_pos A hn)
  have hF := FK5_eq hy
  unfold FK5 at hF
  have hexp : Complex.exp (-(z * (rd A n : ℂ))) =
      ∑ k ∈ range 5, (-(z * (rd A n : ℂ))) ^ k / (k.factorial : ℂ) +
        (1 / (2 * π) : ℂ) * ∫ t : ℝ, (z * (rd A n : ℂ)) ^ (-wline t) * Complex.Gamma (wline t) := by
    rw [← hF]; ring
  rw [LSeries.term_of_ne_zero hn, hexp, mul_add, add_div]
  congr 1
  · rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_sub _ _ hnc, neg_mul_eq_neg_mul, mul_pow,
      ← Complex.cpow_natCast ((rd A n : ℂ)), rd_cpow A hn]
    have hne : (n : ℂ) ^ s ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _
    have hne2 : (n : ℂ) ^ ((k : ℂ) / A.degree) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _
    field_simp
  · have hne : (n : ℂ) ^ s ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _
    have hpt : ∀ t : ℝ, a n * ((z * (rd A n : ℂ)) ^ (-wline t) * Complex.Gamma (wline t)) / (n : ℂ) ^ s =
        z ^ (-wline t) * Complex.Gamma (wline t) * LSeries.term a (s + wline t / A.degree) n := by
      intro t
      rw [LSeries.term_of_ne_zero hn, mul_ofReal_cpow _ _ (rd_pos A hn), rd_cpow A hn,
        Complex.cpow_add _ _ hnc]
      have hne2 : (n : ℂ) ^ (wline t / A.degree) ≠ 0 := by
        rw [Complex.cpow_def_of_ne_zero hnc]; exact Complex.exp_ne_zero _
      rw [show -wline t / A.degree = -(wline t / A.degree) by ring,
        Complex.cpow_neg (n : ℂ) (wline t / A.degree)]
      field_simp
    calc a n * ((1 / (2 * π) : ℂ) * ∫ t : ℝ, (z * (rd A n : ℂ)) ^ (-wline t) * Complex.Gamma (wline t)) /
          (n : ℂ) ^ s
        = (1 / (2 * π) : ℂ) * ∫ t : ℝ, a n * ((z * (rd A n : ℂ)) ^ (-wline t) *
            Complex.Gamma (wline t)) / (n : ℂ) ^ s := by
          rw [integral_div, integral_const_mul]; ring
      _ = _ := by
          congr 1
          exact integral_congr_ae (Eventually.of_forall fun t => hpt t)

theorem continuous_term_wline (a : Coeff) (A : Archimedean) (s : ℂ) (n : ℕ) :
    Continuous fun t : ℝ => LSeries.term a (s + wline t / A.degree) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]; exact continuous_const
  simp only [LSeries.term_of_ne_zero hn]
  refine continuous_const.div ?_ fun t => ?_
  · exact (show Continuous (fun t : ℝ => s + wline t / A.degree) by unfold wline; fun_prop).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hn))
  · rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn)]; exact Complex.exp_ne_zero _

theorem re_add_wline (A : Archimedean) (s : ℂ) (t : ℝ) :
    (s + wline t / A.degree).re = s.re + cLine / A.degree := by
  rcases eq_or_ne A.degree 0 with hd | hd
  · simp [wline, cLine, hd]
  · simp [wline, Complex.div_re, Complex.normSq_ofReal, cLine]
    field_simp

theorem norm_term_wline (a : Coeff) (A : Archimedean) (s : ℂ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term a (s + wline t / A.degree) n‖ =
      ‖LSeries.term a ((s.re + cLine / A.degree : ℝ) : ℂ) n‖ :=
  norm_term_eq_re _ _ _ (by rw [re_add_wline, Complex.ofReal_re]) n

theorem integrable_term_wline (a : Coeff) (A : Archimedean) {G : ℝ → ℂ} (hG : Integrable G)
    (s : ℂ) (n : ℕ) : Integrable fun t => G t * LSeries.term a (s + wline t / A.degree) n := by
  refine (hG.norm.mul_const ‖LSeries.term a ((s.re + cLine / A.degree : ℝ) : ℂ) n‖).mono'
    (hG.aestronglyMeasurable.mul (continuous_term_wline a A s n).aestronglyMeasurable)
    (Eventually.of_forall fun t => ?_)
  rw [norm_mul, norm_term_wline]

theorem summable_integral_term {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    {G : ℝ → ℂ} {s : ℂ} (hs : 1 < s.re + cLine / A.degree) :
    Summable fun n => ∫ t, ‖G t * LSeries.term a (s + wline t / A.degree) n‖ := by
  have hsum := summable_norm_term h (s := ((s.re + cLine / A.degree : ℝ) : ℂ))
    (by rw [Complex.ofReal_re]; exact hs)
  have e : ∀ n, ∫ t, ‖G t * LSeries.term a (s + wline t / A.degree) n‖ =
      (∫ t, ‖G t‖) * ‖LSeries.term a ((s.re + cLine / A.degree : ℝ) : ℂ) n‖ := by
    intro n
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [norm_mul, norm_term_wline]
  simp only [e]
  exact hsum.mul_left _

theorem smooth_large {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (hd : 0 < A.degree) {z : ℂ} (hz : 0 < z.re) {s : ℂ} (hs : 1 + 5 / A.degree < s.re) :
    smTw a A z s = ∑ k ∈ range 5, (-z) ^ k / (k.factorial : ℂ) * g (s - k / A.degree) +
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) *
        g (s + wline t / A.degree) := by
  have hG := integrable_cpow_gamma hz
  have hs' : 1 < s.re + cLine / A.degree := by
    rw [cLine]
    have : 5 / A.degree > 9 / 2 / A.degree := div_lt_div_of_pos_right (by norm_num) hd
    have e : -9 / 2 / A.degree = -(9 / 2 / A.degree) := by ring
    rw [e]; linarith
  have hint := integrable_term_wline a A hG s
  have hsumI := summable_integral_term (G := fun t => z ^ (-wline t) * Complex.Gamma (wline t)) h hs'
  have hk : ∀ k ∈ range 5, 1 < (s - (k : ℂ) / A.degree).re := by
    intro k hk
    have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
    have : (s - (k : ℂ) / A.degree).re = s.re - k / A.degree := by
      simp [Complex.div_re, Complex.normSq_ofReal]; field_simp
    rw [this]
    have : (k : ℝ) / A.degree ≤ 5 / A.degree := div_le_div_of_nonneg_right (by linarith) hd.le
    linarith
  have hsumk : ∀ k ∈ range 5, Summable fun n => (-z) ^ k / (k.factorial : ℂ) *
      LSeries.term a (s - k / A.degree) n := fun k hk' =>
    (summable_norm_iff.mp (summable_norm_term h (hk k hk'))).mul_left _
  have hsumI0 : Summable fun n => ∫ t : ℝ, z ^ (-wline t) *
      Complex.Gamma (wline t) * LSeries.term a (s + wline t / A.degree) n :=
    Summable.of_norm_bounded hsumI fun n => norm_integral_le_integral_norm _
  have hsumI' : Summable fun n => (1 / (2 * π) : ℂ) * ∫ t : ℝ, z ^ (-wline t) *
      Complex.Gamma (wline t) * LSeries.term a (s + wline t / A.degree) n :=
    hsumI0.mul_left _
  set F1 : ℕ → ℂ := fun n => ∑ k ∈ range 5, (-z) ^ k / (k.factorial : ℂ) *
    LSeries.term a (s - k / A.degree) n with hF1
  set F2 : ℕ → ℂ := fun n => (1 / (2 * π) : ℂ) * ∫ t : ℝ, z ^ (-wline t) *
      Complex.Gamma (wline t) * LSeries.term a (s + wline t / A.degree) n with hF2
  have hL : smTw a A z s = ∑' n, (F1 n + F2 n) := by
    unfold smTw LSeries
    exact tsum_congr fun n => term_identity A hz s n
  have hS1 : Summable F1 := summable_sum hsumk
  rw [hL, Summable.tsum_add hS1 hsumI']
  congr 1
  · rw [hF1, Summable.tsum_finsetSum hsumk]
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [tsum_mul_left]
    congr 1
    have := (h.series _ (hk k hk')).LSeries_eq
    simp only [pow_zero, div_one] at this
    exact this
  · rw [hF2, tsum_mul_left]
    congr 1
    rw [integral_tsum_of_summable_integral_norm hint hsumI]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    rw [tsum_mul_left]
    congr 1
    have := (h.series (s + wline t / A.degree) (by rw [re_add_wline]; exact hs')).LSeries_eq
    simp only [pow_zero, div_one] at this
    exact this

theorem smTw_differentiableOn {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    {z : ℂ} (hz : 0 ≤ z.re) : DifferentiableOn ℂ (smTw a A z) {s | 1 < s.re} := by
  have hsumm : ∀ s : ℂ, 1 < s.re →
      LSeriesSummable (fun n => a n * Complex.exp (-(z * (rd A n : ℂ)))) s := by
    intro s hs
    have hn : Summable fun n => ‖LSeries.term a s n‖ := summable_norm_term h hs
    refine Summable.of_norm_bounded hn fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div, norm_mul,
      Complex.norm_exp]
    have : (-(z * (rd A n : ℂ))).re ≤ 0 := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, neg_nonpos]
      exact mul_nonneg hz (rd_pos A hn0).le
    have h1 := Real.exp_le_one_iff.mpr this
    gcongr
    calc ‖a n‖ * Real.exp _ ≤ ‖a n‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = ‖a n‖ := mul_one _
  have hab : LSeries.abscissaOfAbsConv (fun n => a n * Complex.exp (-(z * (rd A n : ℂ)))) ≤ (1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy => hsumm y (by simpa using hy)
  refine (LSeries_differentiableOn _).mono fun s hs => ?_
  change _ < (s.re : EReal)
  exact hab.trans_lt (by exact_mod_cast hs)

theorem g_poly_bound {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (l r : ℝ) : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ u : ℂ, l ≤ u.re → u.re ≤ r →
      ‖g u‖ ≤ C * (1 + |u.im|) ^ k := by
  obtain ⟨C, hC, k, hb⟩ := h.regularized_polynomial_on_strip ha l r
  exact ⟨C, hC, k, fun u hl hr => by simpa [value] using hb u hl hr⟩

def boxS (A : Archimedean) : Set ℂ :=
  {s : ℂ | 1 < s.re} ∩ {s : ℂ | s.re < 2 + 5 / A.degree} ∩ {s : ℂ | |s.im| < 1}

theorem isOpen_boxS (A : Archimedean) : IsOpen (boxS A) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem smooth_box {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (hd : 1 < A.degree) {z : ℂ} (hz : 0 < z.re) {s : ℂ} (hs : s ∈ boxS A) :
    smTw a A z s = ∑ k ∈ range 5, (-z) ^ k / (k.factorial : ℂ) * g (s - k / A.degree) +
      (1 / (2 * π) : ℂ) * ∫ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) *
        g (s + wline t / A.degree) := by
  have hd0 : 0 < A.degree := by linarith
  obtain ⟨K, hK, hb⟩ := gamma_line_bound
  obtain ⟨C, hC, k, hg⟩ := g_poly_bound h ha (1 + cLine / A.degree) (2 + 5 / A.degree)
  have harg : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  set bnd : ℝ → ℝ := fun t => ‖z‖ ^ (9 / 2 : ℝ) * K * (C * 2 ^ k) *
    ((1 + |t|) ^ (k : ℝ) * Real.exp (-((π / 2 - |z.arg|) * |t|))) with hbnd
  have hbint : Integrable bnd :=
    (std_integrable_poly_exp (c := π / 2 - |z.arg|) (B := k) (by linarith)).const_mul _
  have hdiffI : DifferentiableOn ℂ (fun s => ∫ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) *
      g (s + wline t / A.degree)) (boxS A) := by
    refine differentiableOn_integral_of_dominated (isOpen_boxS A) hbint (fun s _ => ?_)
      (fun t => ?_) (fun s hs t => ?_)
    · refine Continuous.aestronglyMeasurable (Continuous.mul (Continuous.mul ?_ continuous_gamma_wline)
        (h.entire.continuous.comp (by unfold wline; fun_prop)))
      exact (show Continuous (fun t : ℝ => -wline t) by unfold wline; fun_prop).const_cpow (Or.inl hz0)
    · exact (DifferentiableOn.const_mul (h.entire.comp_differentiableOn
        (by fun_prop : DifferentiableOn ℂ (fun s : ℂ => s + wline t / A.degree) (boxS A))) _)
    · have hu1 : 1 + cLine / A.degree ≤ (s + wline t / A.degree).re := by
        rw [re_add_wline]; linarith [show 1 < s.re from hs.1.1]
      have hu2 : (s + wline t / A.degree).re ≤ 2 + 5 / A.degree := by
        rw [re_add_wline]
        have : cLine / A.degree ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by rw [cLine]; norm_num) hd0.le
        linarith [show s.re < 2 + 5 / A.degree from hs.1.2]
      have hgu := hg _ hu1 hu2
      have him : |(s + wline t / A.degree).im| ≤ 1 + |t| := by
        have e : (s + wline t / A.degree).im = s.im + t / A.degree := by
          simp [wline, Complex.div_im, Complex.normSq_ofReal]
          rcases eq_or_ne A.degree 0 with h0 | h0
          · simp [h0]
          · field_simp
        rw [e]
        refine (abs_add_le _ _).trans ?_
        have h1 : |t / A.degree| ≤ |t| := by
          rw [abs_div, abs_of_pos hd0]; exact div_le_self (abs_nonneg t) hd.le
        linarith [show |s.im| < 1 from hs.2]
      have hpow : (1 + |(s + wline t / A.degree).im|) ^ k ≤ 2 ^ k * (1 + |t|) ^ (k : ℝ) := by
        rw [Real.rpow_natCast, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg t]) k
      rw [norm_mul, norm_mul]
      calc ‖z ^ (-wline t)‖ * ‖Complex.Gamma (wline t)‖ * ‖g (s + wline t / A.degree)‖
          ≤ (‖z‖ ^ (9 / 2 : ℝ) * Real.exp (|z.arg| * |t|)) * (K * Real.exp (-(π / 2 * |t|))) *
              (C * (2 ^ k * (1 + |t|) ^ (k : ℝ))) := by
            refine mul_le_mul (mul_le_mul (norm_cpow_neg_wline_le hz t) (hb t) (norm_nonneg _)
              (by positivity)) (hgu.trans (mul_le_mul_of_nonneg_left hpow hC.le)) (norm_nonneg _)
              (by positivity)
        _ = bnd t := by
            rw [hbnd]
            simp only
            rw [show Real.exp (-((π / 2 - |z.arg|) * |t|)) =
              Real.exp (|z.arg| * |t|) * Real.exp (-(π / 2 * |t|)) by rw [← Real.exp_add]; ring_nf]
            ring
  have hRHS : DifferentiableOn ℂ (fun s => ∑ k ∈ range 5, (-z) ^ k / (k.factorial : ℂ) *
      g (s - k / A.degree) + (1 / (2 * π) : ℂ) * ∫ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) *
        g (s + wline t / A.degree)) (boxS A) := by
    refine DifferentiableOn.add ?_ (hdiffI.const_mul _)
    refine DifferentiableOn.fun_sum fun k _ => ?_
    exact (h.entire.comp_differentiableOn (by fun_prop)).const_mul _
  have hLHS : DifferentiableOn ℂ (smTw a A z) (boxS A) :=
    (smTw_differentiableOn h hz.le).mono fun s hs => hs.1.1
  have hconn : IsPreconnected (boxS A) := by
    refine Convex.isPreconnected ?_
    refine ((convex_halfSpace_re_gt 1).inter (convex_halfSpace_re_lt _)).inter ?_
    have : {s : ℂ | |s.im| < 1} = Complex.im ⁻¹' Set.Ioo (-1) 1 := by
      ext s; simp [abs_lt]
    rw [this]
    exact (convex_Ioo (-1 : ℝ) 1).linear_preimage Complex.imLm
  set s₁ : ℂ := ((3 / 2 + 5 / A.degree : ℝ) : ℂ) with hs₁
  have hs₁B : s₁ ∈ boxS A := by
    have h5 : 0 < 5 / A.degree := by positivity
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 1 < s₁.re
      simp [hs₁]; linarith
    · show s₁.re < 2 + 5 / A.degree
      simp [hs₁]; linarith
    · show |s₁.im| < 1
      simp [hs₁]
  have hev : smTw a A z =ᶠ[𝓝 s₁] fun s => ∑ k ∈ range 5, (-z) ^ k / (k.factorial : ℂ) *
      g (s - k / A.degree) + (1 / (2 * π) : ℂ) * ∫ t : ℝ, z ^ (-wline t) * Complex.Gamma (wline t) *
        g (s + wline t / A.degree) := by
    have hO : IsOpen {s : ℂ | 1 + 5 / A.degree < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hO.mem_nhds (by simp [hs₁]; norm_num)] with s hs'
    exact smooth_large h hd0 hz hs'
  exact (hLHS.analyticOnNhd (isOpen_boxS A)).eqOn_of_preconnected_of_eventuallyEq
    (hRHS.analyticOnNhd (isOpen_boxS A)) hconn hs₁B hev hs

end Selberg.GapTwo.Std

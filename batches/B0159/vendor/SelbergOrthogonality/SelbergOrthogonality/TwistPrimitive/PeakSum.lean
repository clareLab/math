module

public import SelbergOrthogonality.TwistPrimitive.Contour
public import SelbergOrthogonality.Reflection.Identity

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set
open scoped ComplexConjugate Topology

namespace Selberg.Explicit

lemma iterate_deriv_zero_below {h : ℝ → ℂ} {A₀ : ℝ} (hs : ∀ ξ, ξ < A₀ → h ξ = 0) :
    ∀ N : ℕ, ∀ ξ, ξ < A₀ → (_root_.deriv^[N] h) ξ = 0 := by
  intro N
  induction N with
  | zero => simpa using hs
  | succ N ih =>
    intro ξ hξ
    rw [Function.iterate_succ_apply']
    have hev : (_root_.deriv^[N] h) =ᶠ[𝓝 ξ] fun _ => 0 :=
      eventually_of_mem (Iio_mem_nhds hξ) fun x hx => ih x hx
    rw [hev.deriv_eq]
    simp

namespace Bump

variable {h : ℝ → ℂ} (hb : Bump h)

include hb in
lemma integrable_norm : Integrable fun ξ => ‖h ξ‖ :=
  (hb.continuous.norm).integrable_of_hasCompactSupport hb.supp.norm

omit hb in
lemma lap_le_below (hi : Integrable fun ξ => ‖h ξ‖) {A₀ : ℝ}
    (hs : ∀ ξ, ξ < A₀ → h ξ = 0) {s : ℂ} (hc : s.re ≤ 1 / 2) :
    ‖lap h s‖ ≤ Real.exp ((s.re - 1 / 2) * A₀) * ∫ ξ, ‖h ξ‖ := by
  rw [lap, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall fun ξ => ?_)
  rw [norm_mul, Complex.norm_exp, mul_comm]
  by_cases hξ : ξ < A₀
  · simp [hs ξ hξ]
  push Not at hξ
  gcongr
  have : ((s - 1 / 2) * (ξ : ℂ)).re = (s.re - 1 / 2) * ξ := by simp
  rw [this]
  nlinarith

include hb in
lemma lap_decay_below {A₀ : ℝ} (hs : ∀ ξ, ξ < A₀ → h ξ = 0) {s : ℂ}
    (hc : s.re ≤ 1 / 2) :
    (1 + |s.im|) ^ 3 * ‖lap h s‖ ≤
      4 * Real.exp ((s.re - 1 / 2) * A₀) * ((∫ ξ, ‖h ξ‖) + ∫ ξ, ‖_root_.deriv^[3] h ξ‖) := by
  have h0 := lap_le_below hb.integrable_norm hs hc
  have h3 := lap_le_below (hb.iterate 3).integrable_norm (iterate_deriv_zero_below hs 3) hc
  have hi := hb.lap_iterate 3 s
  have hn : ‖s - 1 / 2‖ ^ 3 * ‖lap h s‖ = ‖lap (_root_.deriv^[3] h) s‖ := by
    rw [← norm_pow, ← norm_mul, hi, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have him : |s.im| ≤ ‖s - 1 / 2‖ := by
    calc |s.im| = |(s - 1 / 2).im| := by simp
      _ ≤ ‖s - 1 / 2‖ := Complex.abs_im_le_norm _
  have hcube : (1 + |s.im|) ^ 3 ≤ 4 * (1 + ‖s - 1 / 2‖ ^ 3) := by
    have ha := abs_nonneg s.im
    have h1 : |s.im| ^ 3 ≤ ‖s - 1 / 2‖ ^ 3 := pow_le_pow_left₀ ha him 3
    nlinarith [sq_nonneg (|s.im| - 1), mul_nonneg ha (sq_nonneg (|s.im| - 1))]
  have hL := norm_nonneg (lap h s)
  have hE := Real.exp_pos ((s.re - 1 / 2) * A₀)
  calc (1 + |s.im|) ^ 3 * ‖lap h s‖ ≤ 4 * (1 + ‖s - 1 / 2‖ ^ 3) * ‖lap h s‖ :=
        mul_le_mul_of_nonneg_right hcube hL
    _ = 4 * (‖lap h s‖ + ‖lap (_root_.deriv^[3] h) s‖) := by rw [← hn]; ring
    _ ≤ _ := by nlinarith

include hb in
lemma decay_norm (B : ℝ) : ∃ C : ℝ, ∀ s : ℂ, |s.re - 1 / 2| ≤ B →
    (1 + ‖s‖) ^ 3 * ‖lap h s‖ ≤ C := by
  obtain ⟨C₀, h₀⟩ := hb.decay 0 B
  obtain ⟨C₃, h₃⟩ := hb.decay 3 B
  refine ⟨32 * (C₀ + C₃), fun s hs => ?_⟩
  have a := h₀ s hs
  have b := h₃ s hs
  simp only [pow_zero, one_mul] at a
  set x := ‖s - 1 / 2‖ with hxdef
  have hx : 0 ≤ x := norm_nonneg _
  have h1 : ‖s‖ ≤ x + 1 / 2 := by
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    calc ‖s‖ = ‖(s - 1 / 2) + 1 / 2‖ := by rw [sub_add_cancel]
      _ ≤ x + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ = x + 1 / 2 := by rw [e]
  have h2 : (1 + ‖s‖) ^ 3 ≤ 32 * (1 + x ^ 3) := by
    have hn := norm_nonneg s
    have h4 : 1 + ‖s‖ ≤ 2 * (1 + x) := by linarith
    have h3 : (1 + ‖s‖) ^ 3 ≤ (2 * (1 + x)) ^ 3 := pow_le_pow_left₀ (by positivity) h4 3
    nlinarith [sq_nonneg (x - 1), mul_nonneg hx (sq_nonneg (x - 1))]
  have hL := norm_nonneg (lap h s)
  calc (1 + ‖s‖) ^ 3 * ‖lap h s‖ ≤ 32 * (1 + x ^ 3) * ‖lap h s‖ :=
        mul_le_mul_of_nonneg_right h2 hL
    _ = 32 * (‖lap h s‖ + x ^ 3 * ‖lap h s‖) := by ring
    _ ≤ 32 * (C₀ + C₃) := by linarith

include hb in
lemma lap_line_integrable (c : ℝ) : Integrable fun t : ℝ => lap h (c + t * I) := by
  obtain ⟨C, hC⟩ := hb.decay_norm |c - 1 / 2|
  have hcont : Continuous fun t : ℝ => lap h (c + t * I) :=
    hb.differentiable.continuous.comp (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h1 := hC (c + t * I) (by simp)
  have hn : |t| ≤ ‖(c : ℂ) + t * I‖ := by
    have := Complex.abs_im_le_norm ((c : ℂ) + t * I)
    simpa using this
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  have hs := norm_nonneg ((c : ℂ) + t * I)
  have ht2 : |t| ^ 2 ≤ ‖(c : ℂ) + t * I‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg t) hn 2
  have ht : 1 + t ^ 2 ≤ (1 + ‖(c : ℂ) + t * I‖) ^ 3 := by
    nlinarith [sq_abs t, mul_nonneg hs hs, pow_nonneg hs 3]
  have hl := norm_nonneg (lap h (c + t * I))
  nlinarith [mul_le_mul_of_nonneg_left ht hl]

include hb in
lemma prime_line (c : ℝ) (w : ℂ) (L : ℝ) :
    ∫ t : ℝ, lap h (c + t * I) * cexp (-((c + t * I + w - 1 / 2) * L)) =
      2 * Real.pi * (h L * cexp (-(w * L))) := by
  have e : ∀ t : ℝ, lap h (c + t * I) * cexp (-((c + t * I + w - 1 / 2) * L)) =
      lap h (c + t * I) * cexp (-((c + t * I) * L)) * cexp ((1 / 2 - w) * L) := by
    intro t
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  calc ∫ t : ℝ, lap h (c + t * I) * cexp (-((c + t * I + w - 1 / 2) * L))
      = ∫ t : ℝ, lap h (c + t * I) * cexp (-((c + t * I) * L)) * cexp ((1 / 2 - w) * L) := by
        congr 1; funext t; exact e t
    _ = 2 * Real.pi * (cexp (-(1 / 2 : ℂ) * L) * h L) * cexp ((1 / 2 - w) * L) := by
        rw [integral_mul_const, hb.line_fourier c L]
    _ = 2 * Real.pi * h L * (cexp (-(1 / 2 : ℂ) * L) * cexp ((1 / 2 - w) * L)) := by ring
    _ = _ := by
        rw [← Complex.exp_add, show -(1 / 2 : ℂ) * L + (1 / 2 - w) * L = -(w * L) by ring]
        ring

end Bump

lemma cpow_prime_eq (p : Nat.Primes) (z : ℂ) :
    ((p : ℕ) : ℂ) ^ z = cexp (z * (Real.log p : ℂ)) := by
  rw [cpow_def_of_ne_zero (Reflection.prime_ne_zero p), mul_comm]
  congr 2
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg _)]

lemma cpow_prime_neg (p : Nat.Primes) (u : ℂ) :
    ((p : ℕ) : ℂ) ^ (-u) = cexp (-(u * (Real.log p : ℂ))) := by
  rw [cpow_prime_eq, neg_mul]

lemma norm_cexp_prime (p : Nat.Primes) (u : ℂ) :
    ‖cexp (-(u * (Real.log p : ℂ)))‖ = (p : ℝ) ^ (-u.re) := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos (by exact_mod_cast p.2.pos)]
  congr 1
  simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

lemma log_shift_le {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    Real.log (q * (2 + |a + b|)) ≤ Real.log (q * (2 + |a|)) + |b| := by
  have h0 : 0 < q := by linarith
  have h1 : 2 + |a + b| ≤ (2 + |a|) * (1 + |b|) := by
    have := abs_add_le a b
    nlinarith [abs_nonneg a, abs_nonneg b]
  have h2 : Real.log (q * (2 + |a + b|)) ≤ Real.log (q * ((2 + |a|) * (1 + |b|))) :=
    Real.log_le_log (by positivity) (by gcongr)
  have h4 : Real.log (q * ((2 + |a|) * (1 + |b|))) =
      Real.log (q * (2 + |a|)) + Real.log (1 + |b|) := by
    rw [← Real.log_mul (by positivity) (by positivity), mul_assoc]
  rw [h4] at h2
  have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + |b| by positivity)
  linarith

section kernel

open Reflection

variable {ι : Type*} [DecidableEq ι] {X : Chars ι} {σ₀ CH : ℝ}

def psum (X : Chars ι) (i j : ι) (h : ℝ → ℂ) (w : ℂ) : ℂ :=
  ∑' p : Nat.Primes, X.val i p * conj (X.val j p) * (Real.log p : ℂ) * h (Real.log p) *
    ((p : ℕ) : ℂ) ^ (-w)

lemma logq_nonneg (X : Chars ι) (i j : ι) (a : ℝ) :
    0 ≤ Real.log (X.q i * X.q j * (2 + |a|)) := by
  let _ := ‹DecidableEq ι›
  apply Real.log_nonneg
  have h1 := X.q_ge i
  have h2 := X.q_ge j
  have h3 := abs_nonneg a
  have h4 : 1 ≤ X.q i * X.q j := by nlinarith
  nlinarith

lemma kernel_CH_nonneg (K : Kernel X σ₀ CH) (i : ι) : 0 ≤ CH := by
  have h := K.bound i i ((max σ₀ 0 : ℝ) : ℂ) (by simp)
  have hq := X.q_ge i
  have hl : 0 < Real.log (X.q i * X.q i * (2 + |((max σ₀ 0 : ℝ) : ℂ).im|)) := by
    apply Real.log_pos
    simp
    nlinarith
  have h0 : 0 ≤ CH * Real.log (X.q i * X.q i * (2 + |((max σ₀ 0 : ℝ) : ℂ).im|)) :=
    (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans h
  exact (mul_nonneg_iff_of_pos_right hl).mp h0

lemma kernel_H_le (K : Kernel X σ₀ CH) (i j : ι) {u : ℂ} (hu : σ₀ ≤ u.re) {a b : ℝ}
    (hab : u.im = a + b) :
    ‖K.H i j u‖ ≤ CH * (Real.log (X.q i * X.q j * (2 + |a|)) + |b|) := by
  have h1 := (le_add_of_nonneg_right (norm_nonneg _)).trans (K.bound i j u hu)
  have hq : 1 ≤ X.q i * X.q j := by
    have := X.q_ge i
    have := X.q_ge j
    nlinarith
  have h2 := log_shift_le hq a b
  rw [hab] at h1
  have hC := kernel_CH_nonneg K i
  calc ‖K.H i j u‖ ≤ CH * Real.log (X.q i * X.q j * (2 + |a + b|)) := h1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hC

lemma integral_line_eq (G : ℂ → ℂ) (σ : ℝ) :
    ∫ t : ℝ, G (σ + t * I) = -I * VerticalIntegral G σ := by
  rw [VerticalIntegral, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

theorem psum_sub_le (K : Kernel X σ₀ CH) (hσ₀ : 1 / 2 < σ₀) {h : ℝ → ℂ} (hb : Bump h)
    {A₀ : ℝ} (hs : ∀ ξ, ξ < A₀ → h ξ = 0) (i j : ι) {w : ℂ} {c' : ℝ} (hc1 : c' ≤ 1 / 2)
    (hc2 : σ₀ ≤ c' + w.re - 1 / 2) (hc3 : c' < 3 / 2 - w.re) :
    ‖psum X i j h w - (if i = j then lap h (3 / 2 - w) else 0)‖ ≤
      2 * Real.exp ((c' - 1 / 2) * A₀) * ((∫ ξ, ‖h ξ‖) + ∫ ξ, ‖_root_.deriv^[3] h ξ‖) *
        (CH * (Real.log (X.q i * X.q j * (2 + |w.im|)) + 1) + 1 / (3 / 2 - w.re - c')) := by
  set c : ℝ := 2 - w.re with hc
  set ρ : ℂ := 3 / 2 - w with hρ
  set δ : ℂ := if i = j then 1 else 0 with hδ
  set G1 : ℂ → ℂ := fun s => lap h s * K.H i j (s + w - 1 / 2) with hG1
  set G2 : ℂ → ℂ := fun s => lap h s / (s - ρ) with hG2
  set Nh := (∫ ξ, ‖h ξ‖) + ∫ ξ, ‖_root_.deriv^[3] h ξ‖ with hNh
  set ℓw := Real.log (X.q i * X.q j * (2 + |w.im|)) with hℓw
  set d := 3 / 2 - w.re - c' with hd
  set M := 4 * Real.exp ((c' - 1 / 2) * A₀) * Nh with hMdef
  have hd0 : 0 < d := by rw [hd]; linarith
  have hρre : ρ.re = 3 / 2 - w.re := by rw [hρ]; simp
  have hcc : c' < c := by rw [hc]; linarith
  have hρc : ρ.re < c := by rw [hρre, hc]; linarith
  have hρc' : c' < ρ.re := by rw [hρre]; linarith
  have hCH := kernel_CH_nonneg K i
  have hℓ : 0 ≤ ℓw := logq_nonneg X i j _
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨Cd, hCd⟩ := hb.decay_norm (|c' - 1 / 2| + |c - 1 / 2|)
  have hstrip : ∀ s : ℂ, c' ≤ s.re → s.re ≤ c → |s.re - 1 / 2| ≤ |c' - 1 / 2| + |c - 1 / 2| := by
    intro s h1 h2
    have a1 := neg_abs_le (c' - 1 / 2)
    have a2 := le_abs_self (c - 1 / 2)
    have a3 := abs_nonneg (c' - 1 / 2)
    have a4 := abs_nonneg (c - 1 / 2)
    rw [abs_le]
    constructor <;> linarith
  have hH : ∀ s : ℂ, c' ≤ s.re → ‖K.H i j (s + w - 1 / 2)‖ ≤ CH * (ℓw + |s.im|) := by
    intro s hs1
    refine kernel_H_le K i j ?_ ?_
    · simp only [sub_re, add_re]
      norm_num
      linarith
    · simp only [sub_im, add_im]
      norm_num
      ring
  have hG1b : ∀ s : ℂ, c' ≤ s.re → s.re ≤ c → ‖G1 s‖ * (1 + ‖s‖) ^ 2 ≤ CH * (ℓw + 1) * Cd := by
    intro s h1 h2
    have a1 := hH s h1
    have a2 := hCd s (hstrip s h1 h2)
    have a3 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
    have hn := norm_nonneg s
    have hl := norm_nonneg (lap h s)
    have a4 : ℓw + |s.im| ≤ (ℓw + 1) * (1 + ‖s‖) := by nlinarith [abs_nonneg s.im]
    have a5 : ‖K.H i j (s + w - 1 / 2)‖ ≤ CH * ((ℓw + 1) * (1 + ‖s‖)) :=
      a1.trans (mul_le_mul_of_nonneg_left a4 hCH)
    show ‖lap h s * K.H i j (s + w - 1 / 2)‖ * (1 + ‖s‖) ^ 2 ≤ _
    rw [norm_mul]
    calc ‖lap h s‖ * ‖K.H i j (s + w - 1 / 2)‖ * (1 + ‖s‖) ^ 2
        ≤ ‖lap h s‖ * (CH * ((ℓw + 1) * (1 + ‖s‖))) * (1 + ‖s‖) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a5 hl) (by positivity)
      _ = CH * (ℓw + 1) * ((1 + ‖s‖) ^ 3 * ‖lap h s‖) := by ring
      _ ≤ CH * (ℓw + 1) * Cd := mul_le_mul_of_nonneg_left a2 (by positivity)
  have hdiff1 : DifferentiableOn ℂ G1 (Icc c' c ×ℂ univ) := by
    intro s hs1
    rw [mem_reProdIm] at hs1
    have hre : 1 / 2 < (s + w - 1 / 2).re := by
      simp only [sub_re, add_re]
      norm_num
      linarith [hs1.1.1]
    have hHd : DifferentiableAt ℂ (K.H i j) (s + w - 1 / 2) :=
      (K.holo i j).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)
    have hcomp : DifferentiableAt ℂ (fun s => K.H i j (s + w - 1 / 2)) s :=
      DifferentiableAt.comp (g := K.H i j) (f := fun s => s + w - 1 / 2) s hHd (by fun_prop)
    exact ((hb.differentiable s).mul hcomp).differentiableWithinAt
  have hsh : VerticalIntegral G1 c = VerticalIntegral G1 c' :=
    shift_strip hcc.le hdiff1 (fun s h1 h2 => hG1b s h1 h2)
  have hres : VerticalIntegral G2 c - VerticalIntegral G2 c' = 2 * Real.pi * I * lap h ρ :=
    residue_strip hb.differentiable hcc (C := Cd) (fun s h1 h2 => by
      have a := hCd s (hstrip s h1 h2)
      have hn := norm_nonneg s
      have hl := norm_nonneg (lap h s)
      have b : (1 + ‖s‖) ^ 2 ≤ (1 + ‖s‖) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left b hl]) hρc' hρc
  have hlc : Continuous fun t : ℝ => lap h (c + t * I) :=
    hb.differentiable.continuous.comp (by fun_prop)
  have hG1i : Integrable fun t : ℝ => G1 (c + t * I) := by
    refine line_integrable ?_ (C := CH * (ℓw + 1) * Cd) fun t => hG1b _ (by simp; linarith)
      (by simp)
    refine hdiff1.continuousOn.comp_continuous (by fun_prop) fun t => ?_
    rw [mem_reProdIm]
    exact ⟨by simp; exact hcc.le, trivial⟩
  have hG2i : Integrable fun t : ℝ => G2 (c + t * I) := by
    have hne : ∀ t : ℝ, (c : ℂ) + t * I - ρ ≠ 0 := by
      intro t h0
      have := congrArg Complex.re h0
      simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
        sub_zero, zero_re, mul_one] at this
      linarith
    refine line_integrable ?_ (C := 2 * Cd) fun t => ?_
    · exact Continuous.div hlc (by fun_prop) hne
    · have a := hCd (c + t * I) (hstrip _ (by simp; linarith) (by simp))
      have hn := norm_nonneg ((c : ℂ) + t * I)
      have hl := norm_nonneg (lap h (c + t * I))
      have b : (1 + ‖(c : ℂ) + t * I‖) ^ 2 ≤ (1 + ‖(c : ℂ) + t * I‖) ^ 3 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      have hge : 1 / 2 ≤ ‖(c : ℂ) + t * I - ρ‖ := by
        have e : ((c : ℂ) + t * I - ρ).re = 1 / 2 := by
          simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
            sub_zero, mul_one]
          rw [hρre, hc]
          ring
        have := Complex.abs_re_le_norm ((c : ℂ) + t * I - ρ)
        rw [e] at this
        norm_num at this
        linarith
      show ‖lap h (c + t * I) / ((c : ℂ) + t * I - ρ)‖ * _ ≤ _
      rw [norm_div]
      have hpos : 0 < ‖(c : ℂ) + t * I - ρ‖ := by linarith
      have h3 : ‖lap h (c + t * I)‖ / ‖(c : ℂ) + t * I - ρ‖ ≤ 2 * ‖lap h (c + t * I)‖ := by
        rw [div_le_iff₀ hpos]
        nlinarith
      calc ‖lap h (c + t * I)‖ / ‖(c : ℂ) + t * I - ρ‖ * (1 + ‖(c : ℂ) + t * I‖) ^ 2
          ≤ 2 * ‖lap h (c + t * I)‖ * (1 + ‖(c : ℂ) + t * I‖) ^ 3 :=
            mul_le_mul h3 b (by positivity) (by positivity)
        _ ≤ 2 * Cd := by nlinarith
  have hpine : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hpi.ne')
  have hpi2 : (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ)) = 1 := inv_mul_cancel₀ hpine
  have hLnn : ∀ p : Nat.Primes, 0 ≤ Real.log p := fun p =>
    Real.log_nonneg (by exact_mod_cast p.2.one_lt.le)
  have hu_re : ∀ t : ℝ, ((c : ℂ) + t * I + w - 1 / 2).re = 3 / 2 := by
    intro t
    simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      mul_one]
    rw [hc]
    norm_num
  have hcoef : ∀ p : Nat.Primes,
      ‖X.val i p * conj (X.val j p) * (Real.log p : ℂ)‖ ≤ Real.log p := by
    intro p
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hLnn p)]
    have a1 := X.val_norm i p
    have a2 := X.val_norm j p
    have a3 := norm_nonneg (X.val i p)
    have a4 := norm_nonneg (X.val j p)
    have a5 := hLnn p
    calc ‖X.val i p‖ * ‖X.val j p‖ * Real.log p ≤ 1 * 1 * Real.log p := by gcongr
      _ = Real.log p := by ring
  set F : Nat.Primes → ℝ → ℂ := fun p t => X.val i p * conj (X.val j p) * (Real.log p : ℂ) *
    (lap h (c + t * I) * cexp (-((c + t * I + w - 1 / 2) * (Real.log p : ℂ)))) with hF
  have hFb : ∀ p : Nat.Primes, ∀ t : ℝ,
      ‖F p t‖ ≤ Real.log p * (p : ℝ) ^ (-(3 / 2 : ℝ)) * ‖lap h (c + t * I)‖ := by
    intro p t
    simp only [hF]
    rw [norm_mul (X.val i p * conj (X.val j p) * (Real.log p : ℂ)), norm_mul (lap h _),
      norm_cexp_prime, hu_re t]
    have hl := norm_nonneg (lap h (c + t * I))
    have hpp : 0 ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    calc ‖X.val i p * conj (X.val j p) * (Real.log p : ℂ)‖ *
          (‖lap h (c + t * I)‖ * (p : ℝ) ^ (-(3 / 2 : ℝ)))
        ≤ Real.log p * (‖lap h (c + t * I)‖ * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (hcoef p) (by positivity)
      _ = _ := by ring
  have hFi : ∀ p : Nat.Primes, Integrable (F p) := by
    intro p
    refine ((hb.lap_line_integrable c).norm.const_mul
      (Real.log p * (p : ℝ) ^ (-(3 / 2 : ℝ)))).mono' ?_ (Eventually.of_forall (hFb p))
    exact (continuous_const.mul (hlc.mul (by fun_prop))).aestronglyMeasurable
  have hFs : Summable fun p : Nat.Primes => ∫ t : ℝ, ‖F p t‖ := by
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun t => norm_nonneg _)
      (fun p => ?_) ((summable_log_rpow (σ := 3 / 2) (by norm_num)).mul_right
        (∫ t : ℝ, ‖lap h (c + t * I)‖))
    calc ∫ t : ℝ, ‖F p t‖ ≤ ∫ t : ℝ, Real.log p * (p : ℝ) ^ (-(3 / 2 : ℝ)) *
          ‖lap h (c + t * I)‖ :=
          integral_mono (hFi p).norm ((hb.lap_line_integrable c).norm.const_mul _) (hFb p)
      _ = _ := by rw [integral_const_mul]
  have hterm : ∀ p : Nat.Primes, X.val i p * conj (X.val j p) * (Real.log p : ℂ) *
      h (Real.log p) * ((p : ℕ) : ℂ) ^ (-w) = (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, F p t := by
    intro p
    have e := hb.prime_line c w (Real.log p)
    simp only [hF]
    rw [integral_const_mul, e, cpow_prime_neg]
    linear_combination (-(X.val i p * conj (X.val j p) * (Real.log p : ℂ)) *
      (h (Real.log p) * cexp (-(w * (Real.log p : ℂ))))) * hpi2
  have hsumF : ∀ t : ℝ, ∑' p, F p t = G1 (c + t * I) + δ * G2 (c + t * I) := by
    intro t
    have hsum := K.sum_eq i j ((c : ℂ) + t * I + w - 1 / 2) (by rw [hu_re t]; norm_num)
    have e1 : ∑' p, F p t = lap h (c + t * I) * ∑' p : Nat.Primes, X.val i p *
        conj (X.val j p) * (Real.log p : ℂ) * (p : ℂ) ^ (-((c : ℂ) + t * I + w - 1 / 2)) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      simp only [hF]
      rw [cpow_prime_neg]
      ring
    have e2 : ∑' p : Nat.Primes, X.val i p * conj (X.val j p) * (Real.log p : ℂ) *
        (p : ℂ) ^ (-((c : ℂ) + t * I + w - 1 / 2)) = K.H i j ((c : ℂ) + t * I + w - 1 / 2) +
          if i = j then 1 / ((c : ℂ) + t * I + w - 1 / 2 - 1) else 0 := by
      rw [hsum]
      ring
    have e3 : (c : ℂ) + t * I + w - 1 / 2 - 1 = c + t * I - ρ := by
      rw [hρ]
      ring
    rw [e1, e2, e3]
    show _ = lap h (c + t * I) * K.H i j (c + t * I + w - 1 / 2) +
      δ * (lap h (c + t * I) / (c + t * I - ρ))
    rw [hδ]
    split_ifs <;> ring
  have hpsum : psum X i j h w = (2 * (Real.pi : ℂ))⁻¹ *
      ((∫ t : ℝ, G1 (c + t * I)) + δ * ∫ t : ℝ, G2 (c + t * I)) := by
    unfold psum
    rw [tsum_congr hterm, tsum_mul_left, integral_tsum_of_summable_integral_norm hFi hFs,
      show (fun t : ℝ => ∑' p, F p t) = fun t : ℝ => G1 (c + t * I) + δ * G2 (c + t * I) from
        funext hsumF, integral_add hG1i (hG2i.const_mul δ), integral_const_mul]
  have hm : (if i = j then lap h ρ else 0) = δ * lap h ρ := by
    rw [hδ]
    split_ifs <;> simp
  have hres' : VerticalIntegral G2 c = VerticalIntegral G2 c' + 2 * Real.pi * I * lap h ρ := by
    rw [← hres]
    ring
  have hI : I * I = -1 := I_mul_I
  have key : psum X i j h w - δ * lap h ρ = (2 * (Real.pi : ℂ))⁻¹ *
      ((∫ t : ℝ, G1 (c' + t * I)) + δ * ∫ t : ℝ, G2 (c' + t * I)) := by
    rw [hpsum, integral_line_eq G1 c, integral_line_eq G2 c, hsh, hres',
      integral_line_eq G1 c', integral_line_eq G2 c']
    linear_combination (-δ * lap h ρ * (2 * (Real.pi : ℂ))⁻¹ * (2 * (Real.pi : ℂ))) * hI +
      (δ * lap h ρ) * hpi2
  have hNh0 : 0 ≤ Nh := add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    (integral_nonneg fun _ => norm_nonneg _)
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hNh0
  have hdne : d ≠ 0 := hd0.ne'
  have hM : ∀ t : ℝ, ‖lap h (c' + t * I)‖ * (1 + |t|) ≤ M * (1 + t ^ 2)⁻¹ := by
    intro t
    have a := hb.lap_decay_below hs (s := (c' : ℂ) + t * I) (by simp; linarith)
    have e1 : ((c' : ℂ) + t * I).re = c' := by simp
    have e2 : ((c' : ℂ) + t * I).im = t := by simp
    rw [e1, e2] at a
    have a' : (1 + |t|) ^ 3 * ‖lap h (c' + t * I)‖ ≤ M := a
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [abs_nonneg t, sq_abs t]
    have hl := norm_nonneg (lap h (c' + t * I))
    have hp : 0 ≤ 1 + |t| := by positivity
    calc ‖lap h (c' + t * I)‖ * (1 + |t|) * (1 + t ^ 2)
        ≤ ‖lap h (c' + t * I)‖ * (1 + |t|) * (1 + |t|) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (mul_nonneg hl hp)
      _ = (1 + |t|) ^ 3 * ‖lap h (c' + t * I)‖ := by ring
      _ ≤ M := a'
  have hb1 : ∀ t : ℝ, ‖G1 (c' + t * I)‖ ≤ M * CH * (ℓw + 1) * (1 + t ^ 2)⁻¹ := by
    intro t
    have e2 : ((c' : ℂ) + t * I).im = t := by simp
    have a1 := hH ((c' : ℂ) + t * I) (by simp)
    rw [e2] at a1
    have a2 := hM t
    have hl := norm_nonneg (lap h (c' + t * I))
    have a3 : ℓw + |t| ≤ (ℓw + 1) * (1 + |t|) := by nlinarith [abs_nonneg t]
    show ‖lap h (c' + t * I) * K.H i j (c' + t * I + w - 1 / 2)‖ ≤ _
    rw [norm_mul]
    calc ‖lap h (c' + t * I)‖ * ‖K.H i j (c' + t * I + w - 1 / 2)‖
        ≤ ‖lap h (c' + t * I)‖ * (CH * ((ℓw + 1) * (1 + |t|))) :=
          mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left a3 hCH)) hl
      _ = (‖lap h (c' + t * I)‖ * (1 + |t|)) * (CH * (ℓw + 1)) := by ring
      _ ≤ (M * (1 + t ^ 2)⁻¹) * (CH * (ℓw + 1)) :=
          mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = M * CH * (ℓw + 1) * (1 + t ^ 2)⁻¹ := by ring
  have hb2 : ∀ t : ℝ, ‖G2 (c' + t * I)‖ ≤ M / d * (1 + t ^ 2)⁻¹ := by
    intro t
    have hge : d ≤ ‖(c' : ℂ) + t * I - ρ‖ := by
      have e : ((c' : ℂ) + t * I - ρ).re = -d := by
        simp only [sub_re, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
          sub_zero, mul_one]
        rw [hρre, hd]
        ring
      have := Complex.abs_re_le_norm ((c' : ℂ) + t * I - ρ)
      rw [e, abs_neg, abs_of_pos hd0] at this
      exact this
    have a2 := hM t
    have hl := norm_nonneg (lap h (c' + t * I))
    show ‖lap h (c' + t * I) / ((c' : ℂ) + t * I - ρ)‖ ≤ _
    rw [norm_div, div_le_iff₀ (by linarith)]
    calc ‖lap h (c' + t * I)‖ ≤ ‖lap h (c' + t * I)‖ * (1 + |t|) :=
          le_mul_of_one_le_right hl (by linarith [abs_nonneg t])
      _ ≤ M * (1 + t ^ 2)⁻¹ := a2
      _ = M / d * (1 + t ^ 2)⁻¹ * d := by field_simp
      _ ≤ M / d * (1 + t ^ 2)⁻¹ * ‖(c' : ℂ) + t * I - ρ‖ :=
          mul_le_mul_of_nonneg_left hge (by positivity)
  have hI1 : ‖∫ t : ℝ, G1 (c' + t * I)‖ ≤ M * CH * (ℓw + 1) * Real.pi := by
    calc _ ≤ ∫ t : ℝ, M * CH * (ℓw + 1) * (1 + t ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall hb1)
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hI2 : ‖∫ t : ℝ, G2 (c' + t * I)‖ ≤ M / d * Real.pi := by
    calc _ ≤ ∫ t : ℝ, M / d * (1 + t ^ 2)⁻¹ :=
          norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
            (Eventually.of_forall hb2)
      _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have hδ1 : ‖δ‖ ≤ 1 := by
    rw [hδ]
    split_ifs <;> simp
  have hk : ‖(2 * (Real.pi : ℂ))⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hm, key, norm_mul, hk]
  have hsum2 : ‖(∫ t : ℝ, G1 (c' + t * I)) + δ * ∫ t : ℝ, G2 (c' + t * I)‖ ≤
      M * CH * (ℓw + 1) * Real.pi + M / d * Real.pi := by
    refine (norm_add_le _ _).trans (add_le_add hI1 ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hδ1).trans hI2
  calc (2 * Real.pi)⁻¹ * ‖(∫ t : ℝ, G1 (c' + t * I)) + δ * ∫ t : ℝ, G2 (c' + t * I)‖
      ≤ (2 * Real.pi)⁻¹ * (M * CH * (ℓw + 1) * Real.pi + M / d * Real.pi) :=
        mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = _ := by
        rw [hMdef]
        field_simp
        ring

end kernel

end Selberg.Explicit

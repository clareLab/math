module

public import SelbergOrthogonality.TwistPrimitive.ExplicitZeros
public import SelbergOrthogonality.TwistPrimitive.Euler
public import SelbergOrthogonality.TwistPrimitive.GammaLog

@[expose] public section

noncomputable section

open Complex Complex.Hadamard MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace Selberg.Explicit

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ} {h : ℝ → ℂ}

lemma logDeriv_xi_right (hC : Continuation a A m g) {b : ℕ → ℕ → ℂ}
    (hrep : ∀ s : ℂ, 1 < s.re → Summable (logTerm b s) ∧ LSeries a s = cexp (∑' i, logTerm b s i))
    {s : ℂ} (hs : 3 / 2 < s.re) :
    logDeriv (xi A m g) s = (m : ℂ) / s + logDeriv A.factor s + (m : ℂ) / (s - 1) +
      primeLog b s := by
  set E : ℂ → ℂ := fun w => ∑' i, logTerm b w i with hEdef
  have hb3 : Summable (logTerm b ((3 / 2 : ℝ) : ℂ)) := (hrep _ (by norm_num)).1
  obtain ⟨hEd, hEder⟩ := logSeries_hasDeriv hb3 hs
  have hU : {w : ℂ | 1 < w.re} ∈ 𝓝 s :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show 1 < s.re by linarith)
  have heq : xi A m g =ᶠ[𝓝 s] ((fun w : ℂ => w ^ m) * A.factor) *
      ((fun w : ℂ => (w - 1) ^ m) * fun w => cexp (E w)) := by
    filter_upwards [hU] with w hw
    have hw0 : (0 : ℝ) < w.re := by linarith
    have hw1 : w - 1 ≠ 0 := by
      intro h0; rw [sub_eq_zero] at h0; rw [h0] at hw; simp at hw
    have hL := lseries_eq hC hw
    rw [(hrep w hw).2] at hL
    have hg : g w = (w - 1) ^ m * cexp (E w) := by
      rw [hL]; field_simp
    simp only [Pi.mul_apply]
    rw [xi_eq_of_re_pos hw0, xiR, hg]
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; simp at hs; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hs; simp at hs; linarith
  have hsp : (0 : ℝ) < s.re := by linarith
  rw [(logDeriv_congr_nhds heq).eq_of_nhds]
  set f1 : ℂ → ℂ := fun w => w ^ m
  set g1 : ℂ → ℂ := fun w => (w - 1) ^ m
  set g2 : ℂ → ℂ := fun w => cexp (E w)
  have hf1 : f1 s ≠ 0 := pow_ne_zero _ hs0
  have hf2 : A.factor s ≠ 0 := factor_ne_zero A hsp
  have hg1 : g1 s ≠ 0 := pow_ne_zero _ hs1
  have hg2 : g2 s ≠ 0 := Complex.exp_ne_zero _
  have hdf1 : DifferentiableAt ℂ f1 s := differentiableAt_id.pow m
  have hdf2 : DifferentiableAt ℂ A.factor s := factor_differentiableAt A hsp
  have hdg1 : DifferentiableAt ℂ g1 s := (differentiableAt_id.sub_const 1).pow m
  have hdg2 : DifferentiableAt ℂ g2 s := hEd.cexp
  rw [logDeriv_mul (f := f1 * A.factor) (g := g1 * g2) s (mul_ne_zero hf1 hf2)
      (mul_ne_zero hg1 hg2) (hdf1.mul hdf2) (hdg1.mul hdg2),
    logDeriv_mul (f := f1) (g := A.factor) s hf1 hf2 hdf1 hdf2,
    logDeriv_mul (f := g1) (g := g2) s hg1 hg2 hdg1 hdg2]
  simp only [f1, g1, g2]
  rw [logDeriv_pow, logDeriv_fun_pow (differentiableAt_id.sub_const 1)]
  have h1 : logDeriv (fun w : ℂ => w - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply]
    have : deriv (fun w : ℂ => w - 1) s = 1 := by simp
    rw [this]
  have h2 : logDeriv (fun w => cexp (E w)) s = primeLog b s := by
    rw [logDeriv_apply, (hEd.hasDerivAt.cexp).deriv, hEder]
    exact mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)
  rw [h1, h2]
  field_simp
  ring

lemma logDeriv_xi_reflect (hC : Continuation a A m g) (s : ℂ) :
    logDeriv (xi A m g) s = -conj (logDeriv (xi A m g) (1 - conj s)) := by
  set Ξ := xi A m g with hΞ
  have hd : Differentiable ℂ Ξ := xi_differentiable hC
  have hfun : Ξ = fun w => A.root * conj (Ξ (1 - conj w)) := funext (xi_equation hC)
  have hroot : A.root ≠ 0 := by rw [← norm_ne_zero_iff, A.hr]; exact one_ne_zero
  have e1 : logDeriv Ξ s = logDeriv (fun w => A.root * conj (Ξ (1 - conj w))) s := by
    conv_lhs => rw [hfun]
  rw [e1, logDeriv_const_mul s A.root hroot]
  have hf : HasDerivAt (fun z => Ξ (1 - z)) (deriv Ξ (1 - conj s) * (-1)) (conj s) :=
    (hd (1 - conj s)).hasDerivAt.comp (conj s) ((hasDerivAt_id (conj s)).const_sub 1)
  have h2 := hf.conj_conj
  rw [conj_conj] at h2
  have h3 : HasDerivAt (fun w => conj (Ξ (1 - conj w))) (-conj (deriv Ξ (1 - conj s))) s := by
    have e : -conj (deriv Ξ (1 - conj s)) = conj (deriv Ξ (1 - conj s) * (-1)) := by
      rw [mul_neg_one, map_neg]
    rw [e]; exact h2
  rw [logDeriv_apply, h3.deriv, logDeriv_apply, map_div₀, neg_div]

lemma integrable_lap_mul (hb : Bump h) (σ : ℝ) {u : ℝ → ℂ} (hu : Continuous u) {N : ℕ} {K : ℝ}
    (hK : ∀ t : ℝ, ‖u t‖ ≤ K * (1 + |t|) ^ N) :
    Integrable fun t : ℝ => lap h (σ + t * I) * u t := by
  obtain ⟨C, hC0, hC⟩ := hb.decay_poly (N + 2) |σ - 1 / 2|
  refine integrable_of_inv_bound (C := |K| * C)
    ((hb.differentiable.continuous.comp (by fun_prop)).mul hu) fun t => ?_
  set z : ℂ := σ + t * I with hz
  have hzr : |z.re - 1 / 2| ≤ |σ - 1 / 2| := by simp [z]
  have ht : |t| ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    simpa [z] using this
  have h2 : ‖lap h z * u t‖ * (1 + ‖z‖) ^ 2 ≤ |K| * C := by
    rw [norm_mul]
    have hu' : ‖u t‖ ≤ |K| * (1 + ‖z‖) ^ N :=
      (hK t).trans (mul_le_mul (le_abs_self K)
        (pow_le_pow_left₀ (by positivity) (by linarith) N) (by positivity) (abs_nonneg K))
    calc ‖lap h z‖ * ‖u t‖ * (1 + ‖z‖) ^ 2
        ≤ ‖lap h z‖ * (|K| * (1 + ‖z‖) ^ N) * (1 + ‖z‖) ^ 2 := by gcongr
      _ = |K| * (‖lap h z‖ * (1 + ‖z‖) ^ (N + 2)) := by ring
      _ ≤ |K| * C := by gcongr; exact hC z hzr
  have := le_inv_of_decay (norm_nonneg _) h2
  have e : z.im = t := by simp [z]
  rw [e] at this
  exact this

lemma vint_add {f₁ f₂ : ℂ → ℂ} {σ : ℝ} (h₁ : Integrable fun t : ℝ => f₁ (σ + t * I))
    (h₂ : Integrable fun t : ℝ => f₂ (σ + t * I)) :
    VerticalIntegral (fun s => f₁ s + f₂ s) σ = VerticalIntegral f₁ σ + VerticalIntegral f₂ σ := by
  simp only [VerticalIntegral, smul_eq_mul]
  rw [integral_add h₁ h₂, mul_add]

lemma integrable_pole (hb : Bump h) (σ : ℝ) (c ρ : ℂ) (hρ : 1 ≤ |σ - ρ.re|) :
    Integrable fun t : ℝ => c * lap h (σ + t * I) / (σ + t * I - ρ) := by
  have hne : ∀ t : ℝ, (σ : ℂ) + t * I - ρ ≠ 0 := fun t h0 => by
    have := one_le_dist_of_re hρ t
    rw [h0, norm_zero] at this
    linarith
  have := integrable_lap_mul hb σ (u := fun t => c / ((σ : ℂ) + t * I - ρ)) (N := 0) (K := ‖c‖)
    (Continuous.div continuous_const (by fun_prop) hne) (fun t => by
      rw [norm_div, pow_zero, mul_one]
      exact div_le_self (norm_nonneg c) (one_le_dist_of_re hρ t))
  refine this.congr (Eventually.of_forall fun t => ?_)
  simp only
  ring

lemma norm_gl_line (A : Archimedean) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → ‖logDeriv A.factor s‖ ≤ K * (1 + ‖s‖))
    {c : ℝ} (h1 : 1 / 2 ≤ c) (h2 : c ≤ 2) (t : ℝ) :
    ‖logDeriv A.factor (c + t * I)‖ ≤ 3 * K * (1 + |t|) ^ 1 := by
  have hb := hK (c + t * I) (by simpa using h1) (by simpa using h2)
  have hn : ‖(c : ℂ) + t * I‖ ≤ 2 + |t| := by
    calc ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = |c| + |t| := by simp
      _ ≤ 2 + |t| := by rw [abs_of_pos (by linarith)]; linarith
  calc ‖logDeriv A.factor (c + t * I)‖ ≤ K * (1 + ‖(c : ℂ) + t * I‖) := hb
    _ ≤ K * (3 * (1 + |t|)) := by gcongr; linarith [abs_nonneg t]
    _ = 3 * K * (1 + |t|) ^ 1 := by ring

lemma gl_continuous (A : Archimedean) {c : ℝ} (hc : 0 < c) :
    Continuous fun t : ℝ => logDeriv A.factor (c + t * I) :=
  (logDeriv_factor_differentiableOn A).continuousOn.comp_continuous (by fun_prop)
    fun t => by simpa using hc

theorem line_side (hC : Continuation a A m g) {b : ℕ → ℕ → ℂ}
    (hrep : ∀ s : ℂ, 1 < s.re → Summable (logTerm b s) ∧ LSeries a s = cexp (∑' i, logTerm b s i))
    (hb : Bump h) :
    VerticalIntegral (fun s => lap h s * logDeriv (xi A m g) s) 2 -
        VerticalIntegral (fun s => lap h s * logDeriv (xi A m g) s) (-1) =
      2 * Real.pi * I * ((m : ℂ) * (lap h 0 + lap h 1)) +
      I * (∫ t : ℝ, lap h ((1 / 2 : ℝ) + t * I) *
        ((2 * (logDeriv A.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ)) -
      2 * Real.pi * I * ∑' i, cexp (-(freq i / 2 : ℂ)) *
        (coef b i * h (freq i) + conj (coef b i) * h (-freq i)) := by
  set Φ := lap h with hΦ
  set Ξ := xi A m g with hΞ
  set Gl := logDeriv A.factor with hGl
  set Pr := primeLog b with hPr
  set Gr : ℂ → ℂ := fun s => -conj (Gl (1 - conj s)) with hGr
  set Pl : ℂ → ℂ := fun s => -conj (Pr (1 - conj s)) with hPl
  set R0 : ℂ → ℂ := fun s => (m : ℂ) * Φ s / (s - 0) with hR0
  set R1 : ℂ → ℂ := fun s => (m : ℂ) * Φ s / (s - 1) with hR1
  have hΦd : Differentiable ℂ Φ := hb.differentiable
  have hb3 : Summable (logTerm b ((3 / 2 : ℝ) : ℂ)) := (hrep _ (by norm_num)).1
  have hcs := summable_coef hb3
  obtain ⟨K, hK0, hK⟩ := logDeriv_factor_bound A
  obtain ⟨K₂, hK₂0, hK₂⟩ := hb.decay_poly 2 (3 / 2)
  obtain ⟨K₃, hK₃0, hK₃⟩ := hb.decay_poly 3 (3 / 2)
  have hstrip : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → |s.re - 1 / 2| ≤ 3 / 2 := by
    intro s h1 h2; rw [abs_le]; constructor <;> linarith
  have hrefl : ∀ σ t : ℝ, 1 - conj ((σ : ℂ) + t * I) = ((1 - σ : ℝ) : ℂ) + t * I := by
    intro σ t; apply Complex.ext <;> simp
  have hdec2 : ∀ t : ℝ, Φ ((2 : ℝ) + t * I) * logDeriv Ξ ((2 : ℝ) + t * I) =
      R0 ((2 : ℝ) + t * I) + R1 ((2 : ℝ) + t * I) +
        (Φ ((2 : ℝ) + t * I) * Gl ((2 : ℝ) + t * I) + Φ ((2 : ℝ) + t * I) * Pr ((2 : ℝ) + t * I)) := by
    intro t
    rw [logDeriv_xi_right hC hrep (by simp; norm_num)]
    simp only [hR0, hR1, sub_zero]
    ring
  have hdec1 : ∀ t : ℝ, Φ ((-1 : ℝ) + t * I) * logDeriv Ξ ((-1 : ℝ) + t * I) =
      R0 ((-1 : ℝ) + t * I) + R1 ((-1 : ℝ) + t * I) +
        (Φ ((-1 : ℝ) + t * I) * Gr ((-1 : ℝ) + t * I) +
          Φ ((-1 : ℝ) + t * I) * Pl ((-1 : ℝ) + t * I)) := by
    intro t
    set z : ℂ := ((-1 : ℝ) : ℂ) + t * I with hz
    have hz0 : z ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp [z] at this
    have hz1 : z - 1 ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; norm_num [z] at this
    have hz2 : 1 - z ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; norm_num [z] at this
    have hw : 3 / 2 < (1 - conj z).re := by simp [z]; norm_num
    rw [logDeriv_xi_reflect hC, logDeriv_xi_right hC hrep hw]
    simp only [hR0, hR1, hGr, hPl, map_add, map_div₀, map_natCast, map_sub, map_one, conj_conj,
      map_neg, sub_zero, sub_sub_cancel_left]
    field_simp
    ring
  have hR0i : ∀ σ : ℝ, (σ = 2 ∨ σ = -1) → Integrable fun t : ℝ => R0 (σ + t * I) := by
    intro σ hσ
    exact integrable_pole hb σ (m : ℂ) 0 (by rcases hσ with rfl | rfl <;> norm_num)
  have hR1i : ∀ σ : ℝ, (σ = 2 ∨ σ = -1) → Integrable fun t : ℝ => R1 (σ + t * I) := by
    intro σ hσ
    exact integrable_pole hb σ (m : ℂ) 1 (by rcases hσ with rfl | rfl <;> norm_num)
  have hGli : ∀ c : ℝ, 1 / 2 ≤ c → c ≤ 2 →
      Integrable fun t : ℝ => Φ (c + t * I) * Gl (c + t * I) := fun c h1 h2 =>
    integrable_lap_mul hb c (gl_continuous A (by linarith)) (norm_gl_line A hK0 hK h1 h2)
  have hGri : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 / 2 →
      Integrable fun t : ℝ => Φ (σ + t * I) * Gr (σ + t * I) := by
    intro σ h1 h2
    refine (integrable_lap_mul hb σ (u := fun t => -conj (Gl (((1 - σ : ℝ) : ℂ) + t * I)))
      (Complex.continuous_conj.comp (gl_continuous A (by linarith))).neg (fun t => by
        rw [norm_neg, Complex.norm_conj]
        exact norm_gl_line A hK0 hK (by linarith) (by linarith) t)).congr
      (Eventually.of_forall fun t => ?_)
    simp only [hGr, hrefl]
    rfl
  have hm1 : ((-1 : ℝ) : ℂ) = -1 := by push_cast; ring
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have h11 : ((1 - -1 : ℝ) : ℂ) = 2 := by norm_num
  set S₀ := ∑' i, ‖coef b i‖ * Real.exp (-(2 * freq i))
  have hPrc : Continuous fun t : ℝ => Pr (((2 : ℝ) : ℂ) + t * I) :=
    (primeLog_continuousOn hb3).comp_continuous (by fun_prop) fun t => by
      show 3 / 2 < _; simp; norm_num
  have hPri : Integrable fun t : ℝ => Φ (((2 : ℝ) : ℂ) + t * I) * Pr (((2 : ℝ) : ℂ) + t * I) :=
    integrable_lap_mul hb 2 (N := 0) (K := S₀) hPrc fun t => by
      rw [pow_zero, mul_one]; exact norm_primeLog_le hcs (by simp)
  have hPli : Integrable fun t : ℝ => Φ (((-1 : ℝ) : ℂ) + t * I) * Pl (((-1 : ℝ) : ℂ) + t * I) := by
    refine (integrable_lap_mul hb (-1) (u := fun t => -conj (Pr (((2 : ℝ) : ℂ) + t * I)))
      (N := 0) (K := S₀) (Complex.continuous_conj.comp hPrc).neg fun t => by
        rw [norm_neg, Complex.norm_conj, pow_zero, mul_one]
        exact norm_primeLog_le hcs (by simp)).congr (Eventually.of_forall fun t => ?_)
    simp only [hPl, hrefl, h11, h2c]
    rfl
  have hV2 : VerticalIntegral (fun s => Φ s * logDeriv Ξ s) 2 =
      VerticalIntegral R0 2 + VerticalIntegral R1 2 +
        (VerticalIntegral (fun s => Φ s * Gl s) 2 + VerticalIntegral (fun s => Φ s * Pr s) 2) := by
    have e : VerticalIntegral (fun s => Φ s * logDeriv Ξ s) 2 =
        VerticalIntegral (fun s => R0 s + R1 s + (Φ s * Gl s + Φ s * Pr s)) 2 := by
      simp only [VerticalIntegral]
      congr 1
      exact integral_congr_ae (Eventually.of_forall hdec2)
    rw [e, vint_add (f₁ := fun s => R0 s + R1 s) (f₂ := fun s => Φ s * Gl s + Φ s * Pr s)
      (by exact (hR0i 2 (.inl rfl)).add (hR1i 2 (.inl rfl)))
      (by exact (hGli 2 (by norm_num) le_rfl).add hPri),
      vint_add (f₁ := R0) (f₂ := R1) (hR0i 2 (.inl rfl)) (hR1i 2 (.inl rfl)),
      vint_add (f₁ := fun s => Φ s * Gl s) (f₂ := fun s => Φ s * Pr s)
        (hGli 2 (by norm_num) le_rfl) hPri]
  have hV1 : VerticalIntegral (fun s => Φ s * logDeriv Ξ s) (-1) =
      VerticalIntegral R0 (-1) + VerticalIntegral R1 (-1) +
        (VerticalIntegral (fun s => Φ s * Gr s) (-1) +
          VerticalIntegral (fun s => Φ s * Pl s) (-1)) := by
    have e : VerticalIntegral (fun s => Φ s * logDeriv Ξ s) (-1) =
        VerticalIntegral (fun s => R0 s + R1 s + (Φ s * Gr s + Φ s * Pl s)) (-1) := by
      simp only [VerticalIntegral]
      congr 1
      exact integral_congr_ae (Eventually.of_forall hdec1)
    rw [e, vint_add (f₁ := fun s => R0 s + R1 s) (f₂ := fun s => Φ s * Gr s + Φ s * Pl s)
      (by exact (hR0i (-1) (.inr rfl)).add (hR1i (-1) (.inr rfl)))
      (by exact (hGri (-1) le_rfl (by norm_num)).add hPli),
      vint_add (f₁ := R0) (f₂ := R1) (hR0i (-1) (.inr rfl)) (hR1i (-1) (.inr rfl)),
      vint_add (f₁ := fun s => Φ s * Gr s) (f₂ := fun s => Φ s * Pl s)
        (hGri (-1) le_rfl (by norm_num)) hPli]
  have hGbd : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → ‖(m : ℂ) * Φ s‖ * (1 + ‖s‖) ^ 2 ≤ m * K₂ := by
    intro s h1 h2
    rw [norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK₂ s (hstrip s h1 h2)) (Nat.cast_nonneg m)
  have hres0 : VerticalIntegral R0 2 - VerticalIntegral R0 (-1) =
      2 * Real.pi * I * ((m : ℂ) * Φ 0) :=
    residue_strip (G := fun s => (m : ℂ) * Φ s) (σ₁ := -1) (σ₂ := 2) (ρ := 0)
      (hΦd.const_mul _) (by norm_num) hGbd (by norm_num) (by norm_num)
  have hres1 : VerticalIntegral R1 2 - VerticalIntegral R1 (-1) =
      2 * Real.pi * I * ((m : ℂ) * Φ 1) :=
    residue_strip (G := fun s => (m : ℂ) * Φ s) (σ₁ := -1) (σ₂ := 2) (ρ := 1)
      (hΦd.const_mul _) (by norm_num) hGbd (by norm_num) (by norm_num)
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hsh2 : VerticalIntegral (fun s => Φ s * Gl s) 2 =
      VerticalIntegral (fun s => Φ s * Gl s) (1 / 2) := by
    refine shift_strip (σ₁ := 1 / 2) (σ₂ := 2) (C := K * K₃) (by norm_num)
      (hΦd.differentiableOn.mul ((logDeriv_factor_differentiableOn A).mono fun s hs => ?_))
      fun s h1 h2 => ?_
    · rw [mem_reProdIm] at hs
      show 0 < s.re
      linarith [hs.1.1]
    · rw [norm_mul]
      have hk := hK s h1 h2
      have h3 := hK₃ s (hstrip s (by linarith) h2)
      calc ‖Φ s‖ * ‖Gl s‖ * (1 + ‖s‖) ^ 2 ≤ ‖Φ s‖ * (K * (1 + ‖s‖)) * (1 + ‖s‖) ^ 2 := by
            gcongr
        _ = K * (‖Φ s‖ * (1 + ‖s‖) ^ 3) := by ring
        _ ≤ K * K₃ := by gcongr
  have hsh1 : VerticalIntegral (fun s => Φ s * Gr s) (1 / 2) =
      VerticalIntegral (fun s => Φ s * Gr s) (-1) := by
    refine shift_strip (σ₁ := -1) (σ₂ := 1 / 2) (C := 2 * K * K₃) (by norm_num)
      (fun s hs => ?_) fun s h1 h2 => ?_
    · rw [mem_reProdIm] at hs
      have hre : 0 < (1 - conj s).re := by simp; linarith [hs.1.2]
      have hd := (logDeriv_factor_differentiableOn A).differentiableAt (hopen.mem_nhds hre)
      exact ((hΦd s).mul (reflect_differentiableAt hd).neg).differentiableWithinAt
    · have hre1 : 1 / 2 ≤ (1 - conj s).re := by simp; linarith
      have hre2 : (1 - conj s).re ≤ 2 := by simp; linarith
      have hk := hK _ hre1 hre2
      have hn : ‖1 - conj s‖ ≤ 1 + ‖s‖ := by
        calc ‖1 - conj s‖ ≤ ‖(1 : ℂ)‖ + ‖conj s‖ := norm_sub_le _ _
          _ = 1 + ‖s‖ := by simp
      have h3 := hK₃ s (hstrip s h1 (by linarith))
      rw [norm_mul]
      simp only [hGr, norm_neg, Complex.norm_conj]
      calc ‖Φ s‖ * ‖Gl (1 - conj s)‖ * (1 + ‖s‖) ^ 2
          ≤ ‖Φ s‖ * (K * (2 * (1 + ‖s‖))) * (1 + ‖s‖) ^ 2 := by
            gcongr
            calc ‖Gl (1 - conj s)‖ ≤ K * (1 + ‖1 - conj s‖) := hk
              _ ≤ K * (2 * (1 + ‖s‖)) := by gcongr; linarith [norm_nonneg s]
        _ = 2 * K * (‖Φ s‖ * (1 + ‖s‖) ^ 3) := by ring
        _ ≤ 2 * K * K₃ := by gcongr
  have hcomb : VerticalIntegral (fun s => Φ s * Gl s) (1 / 2) -
      VerticalIntegral (fun s => Φ s * Gr s) (1 / 2) =
      I * ∫ t : ℝ, Φ ((1 / 2 : ℝ) + t * I) * ((2 * (Gl ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ) := by
    simp only [VerticalIntegral, smul_eq_mul]
    rw [← mul_sub, ← integral_sub (hGli (1 / 2) le_rfl (by norm_num))
      (hGri (1 / 2) (by norm_num) le_rfl)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have e : ((1 - 1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    simp only [hGr, hrefl, e]
    rw [← Complex.add_conj]
    ring
  have hprime : VerticalIntegral (fun s => Φ s * Pr s) 2 -
      VerticalIntegral (fun s => Φ s * Pl s) (-1) =
      I * (-(2 * Real.pi) * ∑' i, cexp (-(freq i / 2 : ℂ)) *
        (coef b i * h (freq i) + conj (coef b i) * h (-freq i))) := by
    have hpl := prime_lines hb hcs
    simp only [VerticalIntegral, smul_eq_mul]
    have e1 : ∫ t : ℝ, Φ (((-1 : ℝ) : ℂ) + t * I) * Pl (((-1 : ℝ) : ℂ) + t * I) =
        -∫ t : ℝ, lap h (-1 + t * I) * conj (primeLog b (2 + t * I)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hPl]
      rw [hrefl, h11, hm1, hΦ, hPr]
      ring
    have e2 : ∫ t : ℝ, Φ (((2 : ℝ) : ℂ) + t * I) * Pr (((2 : ℝ) : ℂ) + t * I) =
        ∫ t : ℝ, lap h (2 + t * I) * primeLog b (2 + t * I) := by
      rw [h2c]
    rw [e1, e2, ← hpl]
    ring
  rw [hV2, hV1]
  linear_combination hres0 + hres1 + hsh2 + hsh1 + hcomb + hprime

theorem explicit_formula (hC : Continuation a A m g) (hE : GlobalEuler a) {b : ℕ → ℕ → ℂ}
    (hrep : ∀ s : ℂ, 1 < s.re → Summable (logTerm b s) ∧ LSeries a s = cexp (∑' i, logTerm b s i))
    (hb : Bump h) :
    (∀ p : divisorZeroIndex₀ (xi A m g) univ, xi A m g (divisorZeroIndex₀_val p) = 0) ∧
    Summable (fun p : divisorZeroIndex₀ (xi A m g) univ => lap h (divisorZeroIndex₀_val p)) ∧
    2 * Real.pi * ((analyticOrderNatAt (xi A m g) 0 : ℂ) * lap h 0 +
        ∑' p : divisorZeroIndex₀ (xi A m g) univ, lap h (divisorZeroIndex₀_val p) -
        (m : ℂ) * (lap h 0 + lap h 1)) =
      (∫ t : ℝ, lap h ((1 / 2 : ℝ) + t * I) *
        ((2 * (logDeriv A.factor ((1 / 2 : ℝ) + t * I)).re : ℝ) : ℂ)) -
      2 * Real.pi * ∑' i, cexp (-(freq i / 2 : ℂ)) *
        (coef b i * h (freq i) + conj (coef b i) * h (-freq i)) := by
  obtain ⟨hz, hs, hZ⟩ := zero_side hC hE hb
  refine ⟨hz, hs, ?_⟩
  have hL := line_side hC hrep hb
  rw [hZ] at hL
  apply mul_left_cancel₀ I_ne_zero
  linear_combination hL

end Selberg.Explicit

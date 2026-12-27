module

public import SelbergOrthogonality.GapTwo.Smooth
public import SelbergOrthogonality.OscillationStrip
public import SelbergOrthogonality.EulerProduct
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology Asymptotics

namespace Selberg.GapTwo

def FX (a : Coeff) (f : Phase) (X : ℝ) (s : ℂ) : ℂ := LSeries (fun n => a n * EC f X n) s

theorem poly_exp_bound (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C, ∀ v : ℝ, (1 + |v|) ^ k * Real.exp (-(b * |v|)) ≤ C * (1 + v ^ 2)⁻¹ := by
  set K : ℝ := ((k + 2).factorial : ℝ)
  refine ⟨max (2 ^ (k + 1)) (2 ^ (k + 1) * K / b ^ (k + 2)), fun v => ?_⟩
  set x := |v|
  have hx : 0 ≤ x := abs_nonneg v
  have hv2 : v ^ 2 = x ^ 2 := (sq_abs v).symm
  rw [hv2]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rcases le_or_gt x 1 with h1 | h1
  · have hA : (1 + x) ^ k * Real.exp (-(b * x)) ≤ 2 ^ k := by
      have he : Real.exp (-(b * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc (1 + x) ^ k * Real.exp (-(b * x)) ≤ 2 ^ k * 1 := by
            gcongr
            linarith
        _ = 2 ^ k := mul_one _
    calc (1 + x) ^ k * Real.exp (-(b * x)) ≤ 2 ^ k := hA
      _ = 2 ^ (k + 1) * (2 : ℝ)⁻¹ := by rw [pow_succ]; field_simp
      _ ≤ 2 ^ (k + 1) * (1 + x ^ 2)⁻¹ := by
          gcongr
          nlinarith
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have hbx : 0 < b * x := by positivity
    have hfac := Real.pow_div_factorial_le_exp _ hbx.le (k + 2)
    have hK : 0 < K := by positivity
    have he : Real.exp (-(b * x)) ≤ K / (b * x) ^ (k + 2) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
      rw [div_le_iff₀ hK] at hfac
      linarith
    have h2 : (1 + x) ^ k ≤ (2 * x) ^ k := by gcongr; linarith
    have hx0 : 0 < x := by linarith
    calc (1 + x) ^ k * Real.exp (-(b * x)) ≤ (2 * x) ^ k * (K / (b * x) ^ (k + 2)) := by
          gcongr
      _ = 2 ^ k * K / b ^ (k + 2) * (x ^ 2)⁻¹ := by
          rw [mul_pow, mul_pow, pow_add x k 2]
          field_simp
      _ ≤ 2 ^ k * K / b ^ (k + 2) * (2 * (1 + x ^ 2)⁻¹) := by
          gcongr
          rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hpos]
          nlinarith
      _ = 2 ^ (k + 1) * K / b ^ (k + 2) * (1 + x ^ 2)⁻¹ := by rw [pow_succ]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem integrable_poly_exp (k : ℕ) {b : ℝ} (hb : 0 < b) (K : ℝ) :
    Integrable (fun v : ℝ => K * ((1 + |v|) ^ k * Real.exp (-(b * |v|)))) := by
  obtain ⟨C, hC⟩ := poly_exp_bound k hb
  refine (integrable_inv_one_add_sq.const_mul (|K| * C)).mono' (by fun_prop)
    (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (1 + |v|) ^ k * Real.exp (-(b * |v|))), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC v) (abs_nonneg K)

theorem coeff_bound {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ ≤ C * (n : ℝ) ^ 2 := by
  have hs := (h.series 2 (by norm_num)).LSeriesSummable
  have hn : Summable fun n => ‖LSeries.term a 2 n‖ := hs.norm
  refine ⟨∑' n, ‖LSeries.term a 2 n‖, tsum_nonneg fun _ => norm_nonneg _, fun n => ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hle : ‖LSeries.term a 2 n‖ ≤ ∑' n, ‖LSeries.term a 2 n‖ :=
    hn.le_tsum n fun j _ => norm_nonneg _
  rw [LSeries.term_of_ne_zero hn0, norm_div, show ((n : ℂ) ^ (2 : ℂ)) = ((n : ℝ) ^ 2 : ℝ) by
    push_cast; exact_mod_cast Complex.cpow_natCast (n : ℂ) 2] at hle
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_le_iff₀ (by positivity)] at hle
  exact hle

theorem exp_small (κ : ℝ) (hκ : 0 < κ) {X : ℝ} (hX : 0 < X) (p : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ p * Real.exp (-((n : ℝ) ^ κ / X)) ≤
      C * (n : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_ge ((p + 2) / κ)
  have hm' : p + 2 ≤ κ * m := by rwa [div_le_iff₀ hκ, mul_comm] at hm
  set K : ℝ := m.factorial * X ^ m
  refine ⟨K, by positivity, fun n hn => ?_⟩
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hy : 0 ≤ (n : ℝ) ^ κ / X := by positivity
  have hfac := Real.pow_div_factorial_le_exp _ hy m
  have he : Real.exp (-((n : ℝ) ^ κ / X)) ≤ K * ((n : ℝ) ^ (κ * m))⁻¹ := by
    rw [Real.exp_neg]
    have h1 : ((n : ℝ) ^ κ / X) ^ m = (n : ℝ) ^ (κ * m) / X ^ m := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hnp.le]
    rw [h1] at hfac
    have hpos : 0 < (n : ℝ) ^ (κ * m) := by positivity
    rw [inv_eq_one_div, inv_eq_one_div, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ (Real.exp_pos _) hpos, one_mul]
    rw [div_div, div_le_iff₀ (by positivity)] at hfac
    unfold K
    linarith
  calc (n : ℝ) ^ p * Real.exp (-((n : ℝ) ^ κ / X))
      ≤ (n : ℝ) ^ p * (K * ((n : ℝ) ^ (κ * m))⁻¹) := by gcongr
    _ = K * (n : ℝ) ^ (p - κ * m) := by
        rw [Real.rpow_sub hnp, div_eq_mul_inv]; ring
    _ ≤ K * (n : ℝ) ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn0 (by linarith))
          (by positivity)

theorem norm_EC_nat (f : Phase) (X : ℝ) (n : ℕ) :
    ‖EC f X n‖ = Real.exp (-((n : ℝ) ^ f.lexp) / X) := by
  unfold EC
  rw [Complex.norm_exp, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    uX_re_ofReal f X (Nat.cast_nonneg n)]

theorem FX_summable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X)
    (s : ℂ) : LSeriesSummable (fun n => a n * EC f X n) s := by
  obtain ⟨C, hC0, hC⟩ := coeff_bound h
  obtain ⟨K, hK0, hK⟩ := exp_small f.lexp hf.lexp_pos hX (2 - s.re)
  have hsum : Summable fun n : ℕ => C * K * (n : ℝ) ^ (-2 : ℝ) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded hsum fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hnp : (0 : ℝ) < n := by linarith
  rw [LSeries.term_of_ne_zero hn0, norm_div, norm_mul, norm_EC_nat,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
  have h1 := hK n (Nat.one_le_iff_ne_zero.mpr hn0)
  rw [neg_div] at *
  calc ‖a n‖ * Real.exp (-((n : ℝ) ^ f.lexp / X)) / (n : ℝ) ^ s.re
      ≤ C * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) ^ f.lexp / X)) / (n : ℝ) ^ s.re := by
        gcongr
        exact hC n
    _ = C * ((n : ℝ) ^ (2 - s.re) * Real.exp (-((n : ℝ) ^ f.lexp / X))) := by
        rw [Real.rpow_sub hnp, Real.rpow_two]
        ring
    _ ≤ C * (K * (n : ℝ) ^ (-2 : ℝ)) := by gcongr
    _ = C * K * (n : ℝ) ^ (-2 : ℝ) := by ring

theorem FX_differentiable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) :
    Differentiable ℂ (FX a f X) := by
  intro s
  have hab : LSeries.abscissaOfAbsConv (fun n => a n * EC f X n) < s.re :=
    (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x := s.re - 1)
      (fun y _ => FX_summable h hf hX y)).trans_lt (by exact_mod_cast (by linarith : s.re - 1 < s.re))
  exact (LSeries_hasDerivAt hab).differentiableAt

theorem deriv_strip {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) (l r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ z : ℂ, l ≤ z.re → z.re ≤ r →
      ‖deriv g z‖ ≤ C * (1 + |z.im|) ^ k := by
  obtain ⟨C, hC, k, hb⟩ := h.regularized_polynomial_on_strip ha (l - 1) (r + 1)
  refine ⟨C * 2 ^ k, by positivity, k, fun z hl hr => ?_⟩
  have hd := norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (f := g) one_pos
    h.entire.diffContOnCl (C := C * 2 ^ k * (1 + |z.im|) ^ k) ?_
  · simpa using hd
  intro w hw
  rw [mem_sphere_iff_norm] at hw
  have hre : |w.re - z.re| ≤ 1 := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hw.le
  have him : |w.im - z.im| ≤ 1 := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hw.le
  rw [abs_le] at hre him
  refine (hb w (by linarith) (by linarith)).trans ?_
  rw [mul_assoc]
  gcongr
  calc (1 + |w.im|) ^ k ≤ (2 * (1 + |z.im|)) ^ k := by
        gcongr
        have : |w.im| ≤ |z.im| + 1 := by
          calc |w.im| = |z.im + (w.im - z.im)| := by ring_nf
            _ ≤ |z.im| + |w.im - z.im| := abs_add_le _ _
            _ ≤ |z.im| + 1 := by gcongr; exact abs_le.mpr ⟨him.1, him.2⟩
        nlinarith [abs_nonneg z.im]
    _ = 2 ^ k * (1 + |z.im|) ^ k := mul_pow _ _ _

theorem MX_line_continuous {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) : Continuous fun v : ℝ => MX f X (c + v * I) := by
  rw [continuous_iff_continuousAt]
  intro v
  have : DifferentiableAt ℂ (MX f X) (c + v * I) :=
    MX_differentiableAt hf hX (by simpa using hc) (by simpa using hc')
  exact this.continuousAt.comp (f := fun v : ℝ => (c : ℂ) + v * I) (by fun_prop)

def MBint (g : ℂ → ℂ) (f : Phase) (X c : ℝ) (s : ℂ) : ℂ :=
  ∫ v : ℝ, g (s + (c + v * I)) * MX f X (c + v * I)

theorem one_add_abs_shift (y v : ℝ) : 1 + |y + v| ≤ (1 + |y|) * (1 + |v|) := by
  have := abs_add_le y v
  nlinarith [abs_nonneg y, abs_nonneg v, mul_nonneg (abs_nonneg y) (abs_nonneg v)]

theorem MBint_differentiable {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) : Differentiable ℂ (MBint g f X c) := by
  intro s₀
  obtain ⟨CM, hCM⟩ := MX_decay hf hX hc hc'
  have hψ := psiX_pos hf hX
  set ψ := psiX f X
  set M : ℝ → ℂ := fun v => MX f X (c + v * I)
  have hMc : Continuous M := MX_line_continuous hf hX hc hc'
  obtain ⟨Cd, hCd, kd, hd⟩ := deriv_strip h ha (s₀.re + c - 1) (s₀.re + c + 1)
  obtain ⟨Cg, hCg, kg, hg⟩ := h.regularized_polynomial_on_strip ha (s₀.re + c - 1) (s₀.re + c + 1)
  have hCM0 : 0 ≤ CM := by
    have h2 := (norm_nonneg _).trans (hCM 0)
    simpa using h2
  set Y := 2 + |s₀.im|
  have hball : ∀ x ∈ Metric.ball s₀ 1, ∀ v : ℝ,
      s₀.re + c - 1 ≤ (x + (c + v * I)).re ∧ (x + (c + v * I)).re ≤ s₀.re + c + 1 ∧
      1 + |(x + (c + v * I)).im| ≤ Y * (1 + |v|) := by
    intro x hx v
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hre : |x.re - s₀.re| ≤ 1 := by
      rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hx.le
    have him : |x.im - s₀.im| ≤ 1 := by
      rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hx.le
    rw [abs_le] at hre
    refine ⟨by simp; linarith, by simp; linarith, ?_⟩
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]
    refine (one_add_abs_shift x.im v).trans ?_
    gcongr
    have : |x.im| ≤ |s₀.im| + 1 := by
      calc |x.im| = |s₀.im + (x.im - s₀.im)| := by ring_nf
        _ ≤ |s₀.im| + |x.im - s₀.im| := abs_add_le _ _
        _ ≤ |s₀.im| + 1 := by gcongr
    unfold Y; linarith
  have hY : 0 ≤ Y := by positivity
  have hcontF : ∀ x : ℂ, Continuous fun v : ℝ => g (x + (c + v * I)) * M v := fun x =>
    (h.entire.continuous.comp (by fun_prop)).mul hMc
  have hcontF' : ∀ x : ℂ, Continuous fun v : ℝ => deriv g (x + (c + v * I)) * M v := fun x =>
    ((h.entire.contDiff (n := 1)).continuous_deriv le_rfl |>.comp (by fun_prop)).mul hMc
  have hint : Integrable (fun v : ℝ => g (s₀ + (c + v * I)) * M v) := by
    refine (integrable_poly_exp kg hψ (Cg * Y ^ kg * CM)).mono' (hcontF s₀).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    obtain ⟨h1, h2, h3⟩ := hball s₀ (Metric.mem_ball_self one_pos) v
    rw [norm_mul]
    calc ‖g (s₀ + (c + v * I))‖ * ‖M v‖
        ≤ (Cg * (1 + |(s₀ + (c + v * I)).im|) ^ kg) * (CM * Real.exp (-(ψ * |v|))) := by
          gcongr
          · exact hg _ h1 h2
          · exact hCM v
      _ ≤ (Cg * (Y * (1 + |v|)) ^ kg) * (CM * Real.exp (-(ψ * |v|))) := by
          gcongr
      _ = Cg * Y ^ kg * CM * ((1 + |v|) ^ kg * Real.exp (-(ψ * |v|))) := by rw [mul_pow]; ring
  have hbd : ∀ᵐ (v : ℝ) ∂volume, ∀ x ∈ Metric.ball s₀ 1,
      ‖deriv g (x + (c + v * I)) * M v‖ ≤
        Cd * Y ^ kd * CM * ((1 + |v|) ^ kd * Real.exp (-(ψ * |v|))) := by
    refine Eventually.of_forall fun v x hx => ?_
    obtain ⟨h1, h2, h3⟩ := hball x hx v
    rw [norm_mul]
    calc ‖deriv g (x + (c + v * I))‖ * ‖M v‖
        ≤ (Cd * (1 + |(x + (c + v * I)).im|) ^ kd) * (CM * Real.exp (-(ψ * |v|))) := by
          gcongr
          · exact hd _ h1 h2
          · exact hCM v
      _ ≤ (Cd * (Y * (1 + |v|)) ^ kd) * (CM * Real.exp (-(ψ * |v|))) := by
          gcongr
      _ = Cd * Y ^ kd * CM * ((1 + |v|) ^ kd * Real.exp (-(ψ * |v|))) := by rw [mul_pow]; ring
  have hdiff : ∀ᵐ (v : ℝ) ∂volume, ∀ x ∈ Metric.ball s₀ 1,
      HasDerivAt (fun x : ℂ => g (x + (c + (v : ℂ) * I)) * M v) (deriv g (x + (c + (v : ℂ) * I)) * M v) x := by
    refine Eventually.of_forall fun v x _ => ?_
    have := (h.entire (x + (c + v * I))).hasDerivAt.comp_add_const x (c + v * I)
    exact this.mul_const (M v)
  obtain ⟨-, hder⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun (x : ℂ) (v : ℝ) => g (x + (c + v * I)) * M v)
    (F' := fun (x : ℂ) (v : ℝ) => deriv g (x + (c + v * I)) * M v) (x₀ := s₀)
    (Metric.ball_mem_nhds s₀ one_pos)
    (Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
    hint (hcontF' s₀).aestronglyMeasurable hbd (integrable_poly_exp kd hψ _) hdiff
  exact hder.differentiableAt

theorem norm_term_line (a : Coeff) (s : ℂ) (c v : ℝ) (n : ℕ) :
    ‖LSeries.term a (s + (c + v * I)) n‖ = ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
  simp

theorem term_split {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) (a : Coeff) (s : ℂ) (n : ℕ) :
    LSeries.term (fun n => a n * EC f X n - a n) s n =
      (1 / (2 * π)) * ∫ v : ℝ, LSeries.term a (s + (c + v * I)) n * MX f X (c + v * I) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hnp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have hinv := EC_sub_one_inversion hf hX hc hc' hnp
  have hpt : ∀ v : ℝ, LSeries.term a (s + (c + v * I)) n * MX f X (c + v * I) =
      (a n / (n : ℂ) ^ s) * ((((n : ℝ) : ℂ)) ^ (-(c + v * I)) * MX f X (c + v * I)) := by
    intro v
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_add _ _ hn, Complex.cpow_neg]
    push_cast
    field_simp
  rw [LSeries.term_of_ne_zero hn0, show a n * EC f X n - a n = a n * (EC f X ((n : ℝ) : ℂ) - 1) by
    push_cast; ring, hinv]
  simp_rw [hpt, integral_const_mul]
  ring

theorem FX_sub_eq {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) {s : ℂ} (hs : 1 - c < s.re) :
    FX a f X s - g s = (1 / (2 * π)) * MBint g f X c s := by
  have hs1 : 1 < s.re := by linarith
  have hser (z : ℂ) (hz : 1 < z.re) : LSeries a z = g z := by
    rw [(h.series z hz).LSeries_eq]; simp
  rw [← hser s hs1]
  unfold FX
  rw [← LSeries_sub (FX_summable h hf hX s) (h.series s hs1).LSeriesSummable]
  unfold LSeries
  have e1 : (fun n => LSeries.term ((fun n => a n * EC f X n) - fun n => a n) s n) =
      fun n => (1 / (2 * π)) * ∫ v : ℝ, LSeries.term a (s + (c + v * I)) n * MX f X (c + v * I) := by
    funext n
    rw [← term_split hf hX hc hc' a s n]
    rfl
  rw [e1, tsum_mul_left]
  congr 1
  obtain ⟨CM, hCM⟩ := MX_decay hf hX hc hc'
  have hψ := psiX_pos hf hX
  have hMc := MX_line_continuous hf hX hc hc'
  have hσ : 1 < ((s.re + c : ℝ) : ℂ).re := by simp; linarith
  have hsum := ((h.series _ hσ).LSeriesSummable).norm
  have hMint : Integrable (fun v : ℝ => ‖MX f X (c + v * I)‖) :=
    ((integrable_exp_neg_abs hψ).const_mul CM).mono' hMc.norm.aestronglyMeasurable
      (Eventually.of_forall fun v => by rw [norm_norm]; exact hCM v)
  have hcontn : ∀ n : ℕ, Continuous fun v : ℝ =>
      LSeries.term a (s + (c + v * I)) n * MX f X (c + v * I) := by
    intro n
    refine Continuous.mul ?_ hMc
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [LSeries.term_zero]; exact continuous_const
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    simp only [LSeries.term_of_ne_zero hn0]
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hn)) fun v => ?_
    rw [Complex.cpow_def_of_ne_zero hn]
    exact Complex.exp_ne_zero _
  have hnorm : ∀ n : ℕ, ∀ v : ℝ, ‖LSeries.term a (s + (c + v * I)) n * MX f X (c + v * I)‖ =
      ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖ * ‖MX f X (c + v * I)‖ := by
    intro n v; rw [norm_mul, norm_term_line]
  rw [integral_tsum_of_summable_integral_norm]
  · unfold MBint
    congr 1
    funext v
    rw [tsum_mul_right]
    congr 1
    have hz : 1 < (s + (c + v * I)).re := by simp; linarith
    rw [← hser _ hz]
    rfl
  · intro n
    refine (hMint.const_mul ‖LSeries.term a ((s.re + c : ℝ) : ℂ) n‖).mono'
      (hcontn n).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [hnorm]
  · simp_rw [hnorm]
    simp_rw [integral_const_mul]
    exact hsum.mul_right _

theorem FX_identity {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g)
    (ha : a 1 = 1) {d : ℝ} {f : Phase} (hf : f.Good d) {X : ℝ} (hX : 0 < X) {c : ℝ}
    (hc : -f.lowexp < c) (hc' : c < 0) (s : ℂ) :
    FX a f X s - g s = (1 / (2 * π)) * MBint g f X c s := by
  have hE := entire_identity (f := fun s => FX a f X s - g s)
    (g := fun s => (1 / (2 * π) : ℂ) * MBint g f X c s)
    ((FX_differentiable h hf hX).sub h.entire)
    ((MBint_differentiable h ha hf hX hc hc').const_mul _) (z := ((2 - c : ℝ) : ℂ)) ?_
  · exact congrFun hE s
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 - c < (((2 - c : ℝ) : ℂ)).re by simp)] with z hz
    exact FX_sub_eq h hf hX hc hc' hz

end Selberg.GapTwo

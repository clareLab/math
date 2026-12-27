module

public import SelbergOrthogonality.GapTwo.RayMain

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

theorem poly_dom {e κ c A : ℝ} (he : 0 ≤ e) (hκ : e < κ) (hc : 0 ≤ c) (hA : 0 < A) :
    ∃ K, 0 ≤ K ∧ ∀ ρ : ℝ, 0 ≤ ρ → c * ρ ^ e ≤ A * ρ ^ κ + K := by
  set ρ₀ : ℝ := max 1 ((c / A) ^ (1 / (κ - e)))
  have hρ₀ : 1 ≤ ρ₀ := le_max_left _ _
  refine ⟨c * ρ₀ ^ e, by positivity, fun ρ hρ => ?_⟩
  rcases le_or_gt ρ ρ₀ with h1 | h1
  · have : c * ρ ^ e ≤ c * ρ₀ ^ e := by gcongr
    have h2 : 0 ≤ A * ρ ^ κ := by positivity
    linarith
  · have hρpos : 0 < ρ := by linarith
    have hpow : c ≤ A * ρ ^ (κ - e) := by
      have h3 : (c / A) ^ (1 / (κ - e)) ≤ ρ := (le_max_right _ _).trans h1.le
      have h4 : c / A ≤ ρ ^ (κ - e) := by
        have := Real.rpow_le_rpow (by positivity) h3 (by linarith : (0:ℝ) ≤ κ - e)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith),
          Real.rpow_one] at this
      rw [div_le_iff₀ hA] at h4
      linarith
    have : c * ρ ^ e ≤ A * ρ ^ κ := by
      calc c * ρ ^ e ≤ A * ρ ^ (κ - e) * ρ ^ e := by gcongr
        _ = A * ρ ^ κ := by rw [mul_assoc, ← Real.rpow_add hρpos]; ring_nf
    have : 0 ≤ c * ρ₀ ^ e := by positivity
    linarith

theorem lower_sum_dom {d : ℝ} {f : Phase} (hf : f.Good d) {A : ℝ} (hA : 0 < A) :
    ∃ K, 0 ≤ K ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      ∑ e ∈ f.support.erase f.lexp, |f e| * e * ρ ^ e ≤ A * ρ ^ f.lexp + K := by
  set S := f.support.erase f.lexp
  have hcard : (0 : ℝ) < S.card + 1 := by positivity
  have hdom : ∀ e ∈ S, ∃ K, 0 ≤ K ∧ ∀ ρ : ℝ, 0 ≤ ρ →
      |f e| * e * ρ ^ e ≤ A / (S.card + 1) * ρ ^ f.lexp + K := by
    intro e he
    have hes := Finset.mem_of_mem_erase he
    have hne := Finset.ne_of_mem_erase he
    have hb := hf.mem_bounds hes
    have he0 := hf.2.2.2 e hes
    exact poly_dom he0.le (lt_of_le_of_ne hb.2 hne) (by positivity) (by positivity)
  choose! K hK0 hK using hdom
  refine ⟨∑ e ∈ S, K e, Finset.sum_nonneg hK0, fun ρ hρ => ?_⟩
  calc ∑ e ∈ S, |f e| * e * ρ ^ e ≤ ∑ e ∈ S, (A / (S.card + 1) * ρ ^ f.lexp + K e) :=
        Finset.sum_le_sum fun e he => hK e he ρ hρ
    _ = S.card * (A / (S.card + 1)) * ρ ^ f.lexp + ∑ e ∈ S, K e := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ A * ρ ^ f.lexp + ∑ e ∈ S, K e := by
        gcongr
        rw [mul_div_assoc', div_le_iff₀ hcard]
        nlinarith

def phiN (f : Phase) : ℝ := min 1 (π / (2 * f.lexp))

theorem phiN_pos {d : ℝ} {f : Phase} (hf : f.Good d) : 0 < phiN f := by
  have := hf.lexp_pos
  unfold phiN
  exact lt_min one_pos (by positivity)

theorem uX_re_ray_formula (f : Phase) (X : ℝ) {ρ ψ : ℝ} (hρ : 0 < ρ) (hψπ : ψ ∈ Ioc (-π) π) :
    (uX f X ((ρ : ℂ) * cexp (ψ * I))).re =
      -(ρ ^ f.lexp * Real.cos (ψ * f.lexp)) / X +
        2 * π * ∑ e ∈ f.support, f e * (ρ ^ e * Real.sin (ψ * e)) := by
  unfold uX fC Finsupp.sum
  simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_sum,
    Complex.im_sum, ray_cpow_re hρ hψπ, ray_cpow_im hρ hψπ, mul_zero, zero_mul, sub_zero,
    Complex.mul_im, add_zero, mul_one, Complex.re_ofNat, Complex.im_ofNat]
  rw [Finset.mul_sum]
  ring_nf

theorem uX_re_ray_neg {d : ℝ} {f : Phase} (hf : f.Good d) :
    ∃ B, 0 ≤ B ∧ ∀ X : ℝ, 0 < X → ∀ ρ θ : ℝ, 0 < ρ → -phiN f ≤ θ → θ ≤ 0 →
      (uX f X ((ρ : ℂ) * cexp (θ * I))).re ≤ B := by
  have hκ := hf.lexp_pos
  set κ := f.lexp
  have hlead : 0 < f κ := hf.2.2.1
  obtain ⟨K, hK0, hK⟩ := lower_sum_dom hf (A := 2 / π * κ * f κ) (by positivity)
  refine ⟨2 * π * (phiN f * K), by have := phiN_pos hf; positivity, fun X hX ρ θ hρ h1 h2 => ?_⟩
  have hφ1 : phiN f ≤ 1 := min_le_left _ _
  have hφ2 : phiN f ≤ π / (2 * κ) := min_le_right _ _
  have hψπ : θ ∈ Ioc (-π) π := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
  rw [uX_re_ray_formula f X hρ hψπ]
  set t := -θ
  have ht0 : 0 ≤ t := by linarith
  have htφ : t ≤ phiN f := by linarith
  have htκ : t * κ ≤ π / 2 := by
    have := mul_le_mul_of_nonneg_right htφ hκ.le
    calc t * κ ≤ phiN f * κ := this
      _ ≤ π / (2 * κ) * κ := by gcongr
      _ = π / 2 := by field_simp
  have hcos : 0 ≤ Real.cos (θ * κ) := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith
  have h1' : -(ρ ^ κ * Real.cos (θ * κ)) / X ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hX.le
  have hsum : ∑ e ∈ f.support, f e * (ρ ^ e * Real.sin (θ * e)) ≤ phiN f * K := by
    rw [← Finset.add_sum_erase _ _ hf.lexp_mem]
    have hmain : f κ * (ρ ^ κ * Real.sin (θ * κ)) ≤ -(2 / π * κ * f κ) * ρ ^ κ * t := by
      have hs : 2 / π * (t * κ) ≤ Real.sin (t * κ) := Real.mul_le_sin (by positivity) htκ
      rw [show θ * κ = -(t * κ) by ring, Real.sin_neg]
      have hρκ : 0 ≤ ρ ^ κ := by positivity
      nlinarith [mul_nonneg hlead.le hρκ]
    have hrest : ∑ e ∈ f.support.erase κ, f e * (ρ ^ e * Real.sin (θ * e)) ≤
        t * ∑ e ∈ f.support.erase κ, |f e| * e * ρ ^ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have he0 := hf.2.2.2 e (Finset.mem_of_mem_erase he)
      have hsin : |Real.sin (θ * e)| ≤ t * e := by
        refine Real.abs_sin_le_abs.trans ?_
        rw [abs_mul, abs_of_pos he0, show |θ| = t by unfold t; rw [abs_of_nonpos h2]]
      calc f e * (ρ ^ e * Real.sin (θ * e)) ≤ |f e * (ρ ^ e * Real.sin (θ * e))| := le_abs_self _
        _ = |f e| * (ρ ^ e * |Real.sin (θ * e)|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hρ.le _)]
        _ ≤ |f e| * (ρ ^ e * (t * e)) := by gcongr
        _ = t * (|f e| * e * ρ ^ e) := by ring
    have hdom := hK ρ hρ.le
    calc f κ * (ρ ^ κ * Real.sin (θ * κ)) +
          ∑ e ∈ f.support.erase κ, f e * (ρ ^ e * Real.sin (θ * e))
        ≤ -(2 / π * κ * f κ) * ρ ^ κ * t + t * (2 / π * κ * f κ * ρ ^ κ + K) := by
          gcongr
          exact hrest.trans (mul_le_mul_of_nonneg_left hdom ht0)
      _ = t * K := by ring
      _ ≤ phiN f * K := by gcongr
  nlinarith [Real.pi_pos]

theorem norm_EC_ray_neg {d : ℝ} {f : Phase} (hf : f.Good d) :
    ∃ B, 0 ≤ B ∧ ∀ X : ℝ, 0 < X → ∀ ρ θ : ℝ, 0 < ρ → -phiN f ≤ θ → θ ≤ 0 →
      ‖EC f X ((ρ : ℂ) * cexp (θ * I))‖ ≤ Real.exp B ∧
      (1 ≤ X → ρ ≤ 1 → ‖EC f X ((ρ : ℂ) * cexp (θ * I)) - 1‖ ≤
        2 * Real.exp B * (1 + 2 * π * f.mass) * ρ ^ f.lowexp) := by
  obtain ⟨B, hB0, hB⟩ := uX_re_ray_neg hf
  refine ⟨B, hB0, fun X hX ρ θ hρ h1 h2 => ⟨?_, fun hX1 hρ1 => ?_⟩⟩
  · unfold EC
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (hB X hX ρ θ hρ h1 h2)
  · unfold EC
    have hmax : max (uX f X ((ρ : ℂ) * cexp (θ * I))).re 0 ≤ B :=
      max_le (hB X hX ρ θ hρ h1 h2) hB0
    have hu := norm_uX_le hf hX1 (z := (ρ : ℂ) * cexp (θ * I)) (by rw [ray_norm hρ.le]; exact hρ1)
    rw [ray_norm hρ.le] at hu
    calc ‖cexp (uX f X ((ρ : ℂ) * cexp (θ * I))) - 1‖
        ≤ 2 * Real.exp (max (uX f X ((ρ : ℂ) * cexp (θ * I))).re 0) *
            ‖uX f X ((ρ : ℂ) * cexp (θ * I))‖ := norm_exp_sub_one_le' _
      _ ≤ 2 * Real.exp B * ((1 + 2 * π * f.mass) * ρ ^ f.lowexp) := by gcongr
      _ = _ := by ring

def RayInt (f : Phase) (X : ℝ) (Lm α : ℂ) (d σ : ℝ) (n : ℕ) (ψ : ℝ) : ℂ :=
  ∫ ρ : ℝ in Ioi 0, (EC f X (ρ * cexp (ψ * I)) - 1) * (ρ : ℂ)⁻¹ *
    (cexp ((α - d * σ) * LamR Lm n ψ ρ / d) * cexp (-cexp (LamR Lm n ψ ρ / d)))

def hK (f : Phase) (X : ℝ) (K0 : ℂ) (d : ℝ) (z : ℂ) : ℂ :=
  (EC f X z - 1) * cexp (-(K0 * z ^ ((1 / d : ℝ) : ℂ)))

theorem log_ray {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioc (-π) π) :
    Complex.log ((ρ : ℂ) * cexp (θ * I)) = Real.log ρ + θ * I := by
  rw [Complex.log_ofReal_mul hρ (Complex.exp_ne_zero _), Complex.log_exp]
  · simpa using hθ.1
  · simpa using hθ.2

theorem ray_cpow_inv (d : ℝ) {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Ioc (-π) π) :
    ((ρ : ℂ) * cexp (θ * I)) ^ ((1 / d : ℝ) : ℂ) = cexp ((Real.log ρ + θ * I) / d) := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (by exact_mod_cast hρ.ne') (Complex.exp_ne_zero _)),
    log_ray hρ hθ]
  congr 1
  push_cast
  ring

theorem rayInt_form (f : Phase) (X : ℝ) (Lm α : ℂ) {d : ℝ} (hd : 0 < d) (σ : ℝ) {n : ℕ}
    (_hn : n ≠ 0) {ψ : ℝ} (hψ : ψ ∈ Ioc (-π) π) :
    RayInt f X Lm α d σ n ψ =
      cexp ((α - d * σ) / d * (Lm + Real.log n)) * (cexp (ψ * I * ((α - d * σ) / d)) *
        ∫ ρ : ℝ in Ioi 0, hK f X (cexp ((Lm + Real.log n) / d)) d (ρ * cexp (ψ * I)) *
          (ρ : ℂ) ^ ((α - d * σ) / d - 1)) := by
  unfold RayInt
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
  have hρ0 : (0 : ℝ) < ρ := hρ
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold hK
  rw [ray_cpow_inv d hρ0 hψ]
  have e1 : (ρ : ℂ) ^ ((α - d * σ) / d - 1) = cexp (Real.log ρ * ((α - d * σ) / d)) * (ρ : ℂ)⁻¹ := by
    rw [Complex.cpow_sub _ _ hρ', Complex.cpow_one, Complex.cpow_def_of_ne_zero hρ',
      show Complex.log (ρ : ℂ) = (Real.log ρ : ℂ) by rw [Complex.ofReal_log hρ0.le],
      div_eq_mul_inv]
  rw [e1]
  have e2 : cexp ((α - d * σ) * LamR Lm n ψ ρ / d) =
      cexp ((α - d * σ) / d * (Lm + Real.log n)) * cexp (ψ * I * ((α - d * σ) / d)) *
        cexp (Real.log ρ * ((α - d * σ) / d)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    unfold LamR
    field_simp
    ring
  have e3 : LamR Lm n ψ ρ / d = (Lm + Real.log n) / d + (Real.log ρ + ψ * I) / d := by
    unfold LamR
    field_simp
    ring
  rw [e2, e3, Complex.exp_add ((Lm + Real.log n) / d)]
  ring

theorem norm_kernel (Lm : ℂ) {d : ℝ} (hd : 0 < d) (n : ℕ) {ρ θ : ℝ} (hρ : 0 < ρ)
    (hθ : θ ∈ Ioc (-π) π) :
    ‖cexp (-(cexp ((Lm + Real.log n) / d) * ((ρ : ℂ) * cexp (θ * I)) ^ ((1 / d : ℝ) : ℂ)))‖ =
      Real.exp (-(Real.exp ((Lm.re + Real.log n + Real.log ρ) / d) *
        Real.cos ((Lm.im + θ) / d))) := by
  rw [ray_cpow_inv d hρ hθ, ← Complex.exp_add, Complex.norm_exp, Complex.neg_re, Complex.exp_re]
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hre : ((Lm + Real.log n) / d + (Real.log ρ + θ * I) / d).re =
      (Lm.re + Real.log n + Real.log ρ) / d := by
    rw [← add_div, Complex.div_ofReal_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul]
    ring
  have him : ((Lm + Real.log n) / d + (Real.log ρ + θ * I) / d).im = (Lm.im + θ) / d := by
    rw [← add_div, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add]
  rw [hre, him]

theorem large_decay {a c C ε d : ℝ} (hc : 0 < c) (hd : 0 < d) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R, 0 < R ∧ ∀ ρ : ℝ, R ≤ ρ → C * (ρ ^ a * Real.exp (-(c * ρ ^ (1 / d)))) ≤ ε := by
  have ht : Tendsto (fun ρ : ℝ => (ρ ^ (1 / d)) ^ (d * a) * Real.exp (-c * ρ ^ (1 / d)))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d * a) c hc).comp
      (tendsto_rpow_atTop (by positivity))
  have hev := (ht.eventually (gt_mem_nhds (show (0:ℝ) < ε / (C + 1) by positivity))).and
    (eventually_gt_atTop (0:ℝ))
  obtain ⟨R, hR⟩ := hev.exists_forall_of_atTop
  refine ⟨max R 1, by positivity, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2⟩ := hR ρ ((le_max_left _ _).trans hρ)
  have hpow : (ρ ^ (1 / d)) ^ (d * a) = ρ ^ a := by
    rw [← Real.rpow_mul h2.le]; congr 1; field_simp
  rw [hpow, neg_mul] at h1
  calc C * (ρ ^ a * Real.exp (-(c * ρ ^ (1 / d)))) ≤ (C + 1) * (ε / (C + 1)) := by
        apply mul_le_mul (by linarith) h1.le (by positivity) (by positivity)
    _ = ε := by field_simp

theorem hK_bound_neg {d₀ : ℝ} {f : Phase} (hf : f.Good d₀) {d : ℝ} (hd : 0 < d) (Lr : ℝ) :
    ∃ CE, 0 ≤ CE ∧ ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, ∀ ρ θ : ℝ, 0 < ρ → -phiN f ≤ θ → θ ≤ 0 →
      ‖hK f X (cexp (((Lr : ℂ) + I * π * d / 2 + Real.log n) / d)) d ((ρ : ℂ) * cexp (θ * I))‖ ≤
        CE * ρ ^ f.lowexp *
          Real.exp (-(Real.exp ((Lr + Real.log n + Real.log ρ) / d) * Real.sin (-θ / d))) := by
  obtain ⟨B, hB0, hB⟩ := norm_EC_ray_neg hf
  set CE := max (2 * Real.exp B * (1 + 2 * π * f.mass)) (Real.exp B + 1)
  refine ⟨CE, by positivity, fun X hX n ρ θ hρ h1 h2 => ?_⟩
  have hX0 : 0 < X := by linarith
  have hφ1 : phiN f ≤ 1 := min_le_left _ _
  have hθπ : θ ∈ Ioc (-π) π := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
  unfold hK
  rw [norm_mul, norm_kernel _ hd n hρ hθπ]
  have hcos : Real.cos ((((Lr : ℂ) + I * π * d / 2).im + θ) / d) = Real.sin (-θ / d) := by
    have : (((Lr : ℂ) + I * π * d / 2).im + θ) / d = π / 2 - (-θ / d) := by
      simp; field_simp; ring
    rw [this, Real.cos_pi_div_two_sub]
  have hre : ((Lr : ℂ) + I * π * d / 2).re = Lr := by simp
  rw [hcos, hre]
  have hEC : ‖EC f X ((ρ : ℂ) * cexp (θ * I)) - 1‖ ≤ CE * ρ ^ f.lowexp := by
    rcases le_or_gt ρ 1 with hρ1 | hρ1
    · exact ((hB X hX0 ρ θ hρ h1 h2).2 hX hρ1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hb := (hB X hX0 ρ θ hρ h1 h2).1
      have hp : 1 ≤ ρ ^ f.lowexp := Real.one_le_rpow hρ1.le hf.lowexp_pos.le
      calc ‖EC f X ((ρ : ℂ) * cexp (θ * I)) - 1‖ ≤ Real.exp B + 1 := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
        _ ≤ CE * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ CE * ρ ^ f.lowexp := by gcongr
  exact mul_le_mul_of_nonneg_right hEC (Real.exp_pos _).le

theorem psiX_le_phiN {d₀ : ℝ} {f : Phase} (hf : f.Good d₀) {X : ℝ} (hX : 0 < X) :
    psiX f X ≤ phiN f := by
  have hκ := hf.lexp_pos
  have hm := f.mass_nonneg
  unfold psiX phiN
  refine min_le_min le_rfl ?_
  calc 1 / (2 * f.lexp * (1 + 8 * π * f.mass * X)) ≤ 1 / (2 * f.lexp) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hκ.le Real.pi_pos.le) hm) hX.le]
    _ ≤ π / (2 * f.lexp) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Real.pi_gt_three]

theorem ray_integrable_of_bound {g : ℝ → ℂ} (hg : ContinuousOn g (Ioi 0)) {C s p b : ℝ}
    (hs : -1 < s) (hp : 0 < p) (hb : 0 < b)
    (hbd : ∀ ρ : ℝ, 0 < ρ → ‖g ρ‖ ≤ C * (ρ ^ s * Real.exp (-(b * ρ ^ p)))) :
    IntegrableOn g (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_rpow hs hp hb).const_mul C
  refine hi.mono' (hg.aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun ρ hρ => ?_)
  rw [neg_mul]
  exact hbd ρ hρ

theorem exp_log_div {Lr : ℝ} {n : ℕ} (hn : n ≠ 0) {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 < d) :
    Real.exp ((Lr + Real.log n + Real.log ρ) / d) =
      (Real.exp Lr * n) ^ (1 / d) * ρ ^ (1 / d) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← Real.mul_rpow (by positivity) hρ.le,
    Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) hρ.ne',
    Real.log_mul (Real.exp_pos _).ne' hn'.ne', Real.log_exp]
  congr 1
  field_simp

theorem hK_differentiableAt (f : Phase) (X : ℝ) (K0 : ℂ) (d : ℝ) {z : ℂ} (hz : z ∈ slitPlane) :
    DifferentiableAt ℂ (hK f X K0 d) z := by
  unfold hK
  exact ((EC_differentiableAt f X hz).sub_const 1).mul
    ((differentiableAt_id.cpow_const hz).const_mul K0).neg.cexp

theorem sin_mono_small {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    Real.sin x ≤ Real.sin y := by
  apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> linarith [Real.pi_gt_three]

theorem rayJ_bound {d₀ : ℝ} {f : Phase} (hf : f.Good d₀) {d : ℝ} (hd1 : 1 ≤ d) (Lr : ℝ)
    {α : ℂ} {σ : ℝ} (hp0 : 0 < α.re - d * σ) :
    ∃ K, ∀ X : ℝ, 1 ≤ X → ∀ n : ℕ, n ≠ 0 →
      ‖RayInt f X ((Lr : ℂ) + I * π * d / 2) α d σ n (-psiX f X)‖ ≤ K * (n : ℝ) ^ (-f.lowexp) := by
  have hd : 0 < d := by linarith
  obtain ⟨CE, hCE0, hCE⟩ := hK_bound_neg hf hd Lr
  set φ := phiN f
  have hφ := phiN_pos hf
  have hφ1 : φ ≤ 1 := min_le_left _ _
  set w : ℂ := (α - d * σ) / d
  have hwre : w.re = (α.re - d * σ) / d := by simp [w, Complex.div_ofReal_re]
  set p0 := (α.re - d * σ) / d
  have hp0' : 0 < p0 := by positivity
  set a := f.lowexp + p0
  have ha : 0 < a := by have := hf.lowexp_pos; positivity
  set sφ := Real.sin (φ / d)
  have hsφ : 0 < sφ := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by have : φ / d ≤ 1 := by rw [div_le_one hd]; linarith
        linarith [Real.pi_gt_three])
  set I0 := ∫ t : ℝ in Ioi 0, t ^ (a - 1) * Real.exp (-(sφ * t ^ (1 / d)))
  set Lm : ℂ := (Lr : ℂ) + I * π * d / 2
  set K := Real.exp (-(w.im * (π * d / 2))) * Real.exp (φ * |w.im|) * CE * I0 *
    Real.exp Lr ^ (-f.lowexp)
  refine ⟨K, fun X hX n hn => ?_⟩
  have hX0 : 0 < X := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set N := Real.exp Lr * n
  have hN : 0 < N := by positivity
  set ψ := -psiX f X
  have hψp := psiX_pos hf hX0
  have hψφ : -φ ≤ ψ := by have := psiX_le_phiN hf hX0; unfold ψ; linarith
  have hψ0 : ψ < 0 := by unfold ψ; linarith
  have hmemψ : ψ ∈ Ioc (-π) π := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
  have hmemφ : -φ ∈ Ioc (-π) π := ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_pos]⟩
  set K0 := cexp ((Lm + Real.log n) / d)
  set h := hK f X K0 d
  have hbd : ∀ ρ θ : ℝ, 0 < ρ → -φ ≤ θ → θ ≤ 0 →
      ‖h ((ρ : ℂ) * cexp (θ * I))‖ ≤ CE * ρ ^ f.lowexp *
        Real.exp (-(N ^ (1 / d) * Real.sin (-θ / d) * ρ ^ (1 / d))) := by
    intro ρ θ hρ h1 h2
    have := hCE X hX n ρ θ hρ h1 h2
    rw [exp_log_div hn hρ hd] at this
    convert this using 3
    ring
  have hsin : ∀ θ : ℝ, -φ ≤ θ → θ ≤ ψ → Real.sin (psiX f X / d) ≤ Real.sin (-θ / d) := by
    intro θ h1 h2
    apply sin_mono_small (by positivity)
    · apply div_le_div_of_nonneg_right _ hd.le; unfold ψ at h2; linarith
    · rw [div_le_one hd]; linarith
  have hs1 : 0 < Real.sin (psiX f X / d) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by have : psiX f X / d ≤ 1 := by
          rw [div_le_one hd]; linarith [psiX_le_one f X]
        linarith [Real.pi_gt_three])
  have hcont : ∀ θ : ℝ, |θ| ≤ 1 → ContinuousOn
      (fun ρ : ℝ => h ((ρ : ℂ) * cexp (θ * I)) * (ρ : ℂ) ^ (w - 1)) (Ioi 0) := by
    intro θ hθ ρ hρ
    have hρ0 : (0:ℝ) < ρ := hρ
    have h1 := hK_differentiableAt f X K0 d (ray_mem_slitPlane hρ0 hθ)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.mul ?_ ?_)
    · exact ContinuousAt.comp (g := h) (f := fun ρ : ℝ => (ρ : ℂ) * cexp (θ * I))
        h1.continuousAt (by fun_prop)
    · exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hρ0.ne'))
  have hint : ∀ θ : ℝ, -φ ≤ θ → θ ≤ ψ → IntegrableOn
      (fun ρ : ℝ => h ((ρ : ℂ) * cexp (θ * I)) * (ρ : ℂ) ^ (w - 1)) (Ioi 0) := by
    intro θ h1 h2
    have hθ1 : |θ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hsθ := hsin θ h1 h2
    refine ray_integrable_of_bound (hcont θ hθ1) (C := CE) (s := a - 1)
      (p := 1 / d) (b := N ^ (1 / d) * Real.sin (-θ / d)) (by linarith) (by positivity)
      (by have := hs1.trans_le hsθ; positivity) fun ρ hρ => ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ]
    have hre : (w - 1).re = p0 - 1 := by rw [Complex.sub_re, hwre]; simp
    rw [hre]
    calc ‖h ((ρ : ℂ) * cexp (θ * I))‖ * ρ ^ (p0 - 1)
        ≤ CE * ρ ^ f.lowexp * Real.exp (-(N ^ (1 / d) * Real.sin (-θ / d) * ρ ^ (1 / d))) *
            ρ ^ (p0 - 1) := by
          gcongr; exact hbd ρ θ hρ h1 (by linarith)
      _ = CE * (ρ ^ (a - 1) * Real.exp (-(N ^ (1 / d) * Real.sin (-θ / d) * ρ ^ (1 / d)))) := by
          rw [show a - 1 = f.lowexp + (p0 - 1) by unfold a; ring, Real.rpow_add hρ]; ring
  have hrot := ray_rotate (h := h) hψφ w
    (fun ρ θ hρ h1 h2 => hK_differentiableAt f X K0 d (ray_mem_slitPlane hρ
      (by rw [abs_le]; constructor <;> linarith)))
    (fun ε hε => by
      obtain ⟨r, hr, hr'⟩ := small_rpow (p := f.lowexp + p0) (by positivity) hCE0 hε
      obtain ⟨R, hR, hR'⟩ := large_decay (a := f.lowexp + p0)
        (c := N ^ (1 / d) * Real.sin (psiX f X / d)) (by positivity) hd hCE0 hε
      refine ⟨r, R, hr, fun ρ θ hρ h1 h2 hρ' => ?_⟩
      have hb := hbd ρ θ hρ h1 (by linarith)
      rw [hwre]
      rcases hρ' with hρ' | hρ'
      · calc ‖h ((ρ : ℂ) * cexp (θ * I))‖ * ρ ^ p0
            ≤ CE * ρ ^ f.lowexp * 1 * ρ ^ p0 := by
              gcongr
              exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by
                have := hs1.trans_le (hsin θ h1 h2)
                have : 0 ≤ N ^ (1 / d) * Real.sin (-θ / d) * ρ ^ (1 / d) := by positivity
                linarith)) (by positivity))
          _ = CE * ρ ^ (f.lowexp + p0) := by rw [mul_one, mul_assoc, ← Real.rpow_add hρ]
          _ ≤ ε := hr' ρ hρ hρ'
      · calc ‖h ((ρ : ℂ) * cexp (θ * I))‖ * ρ ^ p0
            ≤ CE * ρ ^ f.lowexp * Real.exp (-(N ^ (1 / d) * Real.sin (psiX f X / d) *
                ρ ^ (1 / d))) * ρ ^ p0 := by
              gcongr
              refine hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
              have := hsin θ h1 h2
              have : N ^ (1 / d) * Real.sin (psiX f X / d) * ρ ^ (1 / d) ≤
                  N ^ (1 / d) * Real.sin (-θ / d) * ρ ^ (1 / d) := by gcongr
              linarith
          _ = CE * (ρ ^ (f.lowexp + p0) * Real.exp (-(N ^ (1 / d) * Real.sin (psiX f X / d) *
                ρ ^ (1 / d)))) := by rw [Real.rpow_add hρ]; ring
          _ ≤ ε := hR' ρ hρ')
    (hint (-φ) le_rfl hψφ) (hint ψ hψφ le_rfl)
  rw [rayInt_form f X Lm α hd σ hn hmemψ, ← hrot]
  have hcst : ‖cexp ((α - d * σ) / d * (Lm + Real.log n))‖ =
      N ^ p0 * Real.exp (-(w.im * (π * d / 2))) := by
    rw [Complex.norm_exp]
    have : ((α - d * σ) / d * (Lm + Real.log n)).re =
        p0 * Real.log N + -(w.im * (π * d / 2)) := by
      change (w * (Lm + Real.log n)).re = _
      rw [Complex.mul_re, hwre]
      simp only [Lm, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.div_ofNat_re,
        Complex.div_ofNat_im]
      unfold N
      rw [Real.log_mul (Real.exp_pos _).ne' hn'.ne', Real.log_exp]
      simp
      ring
    rw [this, Real.exp_add, Real.rpow_def_of_pos hN, mul_comm (Real.log N)]
  have hφw : ‖cexp ((-φ : ℝ) * I * w)‖ ≤ Real.exp (φ * |w.im|) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    nlinarith [le_abs_self w.im, hφ.le]
  have hsub : ∫ ρ : ℝ in Ioi 0, ρ ^ (a - 1) * Real.exp (-(sφ * N ^ (1 / d) * ρ ^ (1 / d))) =
      N ^ (-a) * I0 := by
    have h1 := integral_comp_mul_left_Ioi
      (fun t : ℝ => t ^ (a - 1) * Real.exp (-(sφ * t ^ (1 / d)))) 0 hN
    simp only [mul_zero] at h1
    have h2 : ∀ ρ ∈ Ioi (0:ℝ), (N * ρ) ^ (a - 1) * Real.exp (-(sφ * (N * ρ) ^ (1 / d))) =
        N ^ (a - 1) * (ρ ^ (a - 1) * Real.exp (-(sφ * N ^ (1 / d) * ρ ^ (1 / d)))) := by
      intro ρ hρ
      rw [Real.mul_rpow hN.le (le_of_lt hρ), Real.mul_rpow hN.le (le_of_lt hρ)]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul, smul_eq_mul] at h1
    have hNa : N ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
    have hJ : (∫ ρ : ℝ in Ioi 0, ρ ^ (a - 1) * Real.exp (-(sφ * N ^ (1 / d) * ρ ^ (1 / d)))) =
        N⁻¹ * I0 / N ^ (a - 1) := by
      rw [eq_div_iff hNa, mul_comm, h1]
    rw [hJ]
    have hNa' : N ^ (-a) = N⁻¹ / N ^ (a - 1) := by
      rw [Real.rpow_neg hN.le, Real.rpow_sub_one hN.ne']
      field_simp
    rw [hNa']
    ring
  have hInt : ‖∫ ρ : ℝ in Ioi 0, h ((ρ : ℂ) * cexp ((-φ : ℝ) * I)) * (ρ : ℂ) ^ (w - 1)‖ ≤
      CE * (N ^ (-a) * I0) := by
    rw [← hsub, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun ρ hρ => ?_))
    · have hI : IntegrableOn (fun ρ : ℝ => CE * (ρ ^ (a - 1) *
          Real.exp (-(sφ * N ^ (1 / d)) * ρ ^ (1 / d)))) (Ioi 0) :=
        (integrableOn_rpow_mul_exp_neg_mul_rpow (s := a - 1) (p := 1 / d)
          (b := sφ * N ^ (1 / d)) (by linarith) (by positivity) (by positivity)).const_mul CE
      exact hI.congr_fun (fun ρ _ => by simp only [neg_mul]) measurableSet_Ioi
    · have hρ0 : (0:ℝ) < ρ := hρ
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hρ0]
      have hre : (w - 1).re = p0 - 1 := by rw [Complex.sub_re, hwre]; simp
      rw [hre]
      have hb := hbd ρ (-φ) hρ0 le_rfl (by linarith)
      rw [show -(-φ) / d = φ / d by ring] at hb
      calc ‖h ((ρ : ℂ) * cexp ((-φ : ℝ) * I))‖ * ρ ^ (p0 - 1)
          ≤ CE * ρ ^ f.lowexp * Real.exp (-(N ^ (1 / d) * sφ * ρ ^ (1 / d))) * ρ ^ (p0 - 1) := by
            gcongr
        _ = CE * (ρ ^ (a - 1) * Real.exp (-(sφ * N ^ (1 / d) * ρ ^ (1 / d)))) := by
            rw [show a - 1 = f.lowexp + (p0 - 1) by unfold a; ring, Real.rpow_add hρ0]; ring_nf
  rw [norm_mul, norm_mul, hcst]
  have hNlow : N ^ p0 * N ^ (-a) = Real.exp Lr ^ (-f.lowexp) * (n : ℝ) ^ (-f.lowexp) := by
    rw [← Real.rpow_add hN, show p0 + -a = -f.lowexp by unfold a; ring, Real.mul_rpow
      (Real.exp_pos _).le hn'.le]
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  calc N ^ p0 * Real.exp (-(w.im * (π * d / 2))) *
        (‖cexp ((-φ : ℝ) * I * w)‖ *
          ‖∫ ρ : ℝ in Ioi 0, h ((ρ : ℂ) * cexp ((-φ : ℝ) * I)) * (ρ : ℂ) ^ (w - 1)‖)
      ≤ N ^ p0 * Real.exp (-(w.im * (π * d / 2))) *
          (Real.exp (φ * |w.im|) * (CE * (N ^ (-a) * I0))) := by gcongr
    _ = Real.exp (-(w.im * (π * d / 2))) * Real.exp (φ * |w.im|) * CE * I0 *
          (N ^ p0 * N ^ (-a)) := by ring
    _ = K * (n : ℝ) ^ (-f.lowexp) := by rw [hNlow]; unfold K; ring

end Selberg.GapTwo

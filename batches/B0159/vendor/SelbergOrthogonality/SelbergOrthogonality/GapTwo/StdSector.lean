module

public import SelbergOrthogonality.GapTwo.StdKernel

@[expose] public section

noncomputable section

open Real Finset
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

theorem gamma_sector : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z : ℂ, |z.re| ≤ |z.im| → 4 ≤ |z.im| →
    ∃ E : ℂ, ‖E‖ ≤ 16 ∧ Complex.Gamma z = C₀ * Complex.exp (stirlingLog z + E) := by
  obtain ⟨C₀, hC₀, hG⟩ := complexStirling
  refine ⟨C₀, hC₀, fun z hz him => ?_⟩
  set N : ℕ := ⌈|z.re|⌉₊ + 1 with hN
  have hNlo : |z.re| + 1 ≤ N := by
    rw [hN, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil |z.re|]
  have hNhi : (N : ℝ) ≤ |z.im| + 2 := by
    rw [hN, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (abs_nonneg z.re)]
  have hzk : ∀ k : ℕ, z + k ≠ 0 := by
    intro k he
    have := congrArg Complex.im he
    simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.zero_im] at this
    rw [this, abs_zero] at him
    linarith
  have hpos : 0 < (z + N).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [neg_abs_le z.re]
  have hbase : ∀ k : ℕ, |z.im| ≤ ‖z + k‖ := fun k => by
    simpa only [Complex.add_im, Complex.natCast_im, add_zero] using Complex.abs_im_le_norm (z + k)
  have hstep : ∀ k : ℕ, ‖stirlingIncrement (z + k)‖ ≤ 4 / |z.im| := by
    intro k
    have harg : |(z + k).arg| ≤ 3 * π / 4 := by
      apply abs_arg_le_of_re (hzk k)
      simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.add_re, Complex.natCast_re]
      linarith [neg_abs_le z.re, Nat.cast_nonneg (α := ℝ) k]
    have h := stirlingLog_shift (a := 1) (hzk k) harg (by norm_num : ‖(1 : ℂ)‖ ≤ 1)
      (le_refl 1) (by linarith [hbase k])
    exact (by simpa [stirlingIncrement] using h : ‖stirlingIncrement (z + k)‖ ≤ 4 / ‖z + k‖).trans
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (hbase k))
  have htel : ∀ M : ℕ, stirlingLog (z + M) - stirlingLog z - ∑ k ∈ range M, Complex.log (z + k) =
      ∑ k ∈ range M, stirlingIncrement (z + k) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, sum_range_succ, ← ih, Nat.cast_succ]
      unfold stirlingIncrement
      ring_nf
  set E := stirlingRemainder (z + N) + ∑ k ∈ range N, stirlingIncrement (z + k) with hE
  have hS : ‖∑ k ∈ range N, stirlingIncrement (z + k)‖ ≤ 4 * N / |z.im| := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hstep k).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]
    ring
  have hR := stirlingRemainder_bound hpos (by linarith [hbase N] : 2 ≤ ‖z + N‖)
  have hR' : ‖stirlingRemainder (z + N)‖ ≤ 8 / |z.im| := hR.trans
    (by rw [div_le_div_iff₀ (by linarith [hbase N]) (by linarith)]; linarith [hbase N])
  refine ⟨E, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add hR' hS).trans ?_)
    rw [← add_div, div_le_iff₀ (by linarith)]
    linarith
  · have hprod := gamma_add_nat_eq_prod z hzk N
    rw [prod_eq_exp_sum_log z hzk N, hG (z + N) hpos] at hprod
    have hne : Complex.exp (∑ k ∈ range N, Complex.log (z + k)) ≠ 0 := Complex.exp_ne_zero _
    have hΓ : Complex.Gamma z = (C₀ : ℂ) * Complex.exp (stirlingLog (z + N) + stirlingRemainder (z + N)) /
        Complex.exp (∑ k ∈ range N, Complex.log (z + k)) := by
      apply (eq_div_iff hne).2
      rw [mul_comm]
      exact hprod.symm
    rw [hΓ, mul_div_assoc, ← Complex.exp_sub]
    congr 2
    have ht := htel N
    rw [hE]
    linear_combination ht

theorem gamma_affine_sector : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ B b : ℝ, 1 ≤ B → b ≠ 0 →
    ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧ ∀ a w : ℂ, ‖a‖ ≤ B → 2 * |w.re| ≤ |w.im| → V ≤ |w.im| →
      ∃ E : ℂ, ‖E‖ ≤ C ∧ Complex.Gamma (a + b * w) =
        C₀ * Complex.exp ((a + b * w - 1 / 2) * Complex.log (b * w) - b * w + E) := by
  obtain ⟨C₀, hC₀, hG⟩ := gamma_sector
  refine ⟨C₀, hC₀, fun B b hB hb => ?_⟩
  have hbp : 0 < |b| := abs_pos.mpr hb
  refine ⟨(4 * B + 4) / |b|, 4 * B ^ 2 + 16, by positivity, by positivity, fun a w ha hre him => ?_⟩
  have hBim : 4 * B + 4 ≤ |b| * |w.im| := by
    rw [div_le_iff₀ hbp] at him
    linarith
  have hw0 : w ≠ 0 := by
    intro he; rw [he, Complex.zero_im, abs_zero, mul_zero] at hBim; linarith
  set z := (b : ℂ) * w with hz
  have hz0 : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hb) hw0
  have hzre : z.re = b * w.re := by simp [hz]
  have hzim : z.im = b * w.im := by simp [hz]
  have hzabs : |z.im| = |b| * |w.im| := by rw [hzim, abs_mul]
  have hzabs2 : 2 * |z.re| ≤ |z.im| := by
    rw [hzre, abs_mul, hzabs]
    nlinarith [mul_le_mul_of_nonneg_left hre hbp.le]
  have hzarg : |z.arg| ≤ 3 * π / 4 := abs_arg_le_of_re hz0 (by linarith [neg_abs_le z.re])
  have hzB : 4 * B ≤ ‖z‖ := by linarith [Complex.abs_im_le_norm z]
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have hsh := stirlingLog_shift hz0 hzarg ha hB hzB
  have hRe : |(a+z).re| ≤ B + |z.re| := by
    rw [Complex.add_re]
    linarith [abs_add_le a.re z.re, Complex.abs_re_le_norm a]
  have hIm : |z.im| - B ≤ |(a+z).im| := by
    rw [Complex.add_im]
    have hi := abs_sub (a.im + z.im) a.im
    rw [add_sub_cancel_left] at hi
    linarith [Complex.abs_im_le_norm a]
  obtain ⟨E₀,hE₀,hΓ⟩ := hG (a+z) (by linarith) (by linarith)
  refine ⟨stirlingLog (z+a) - stirlingLog z - a * Complex.log z + E₀, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add hsh hE₀).trans ?_)
    gcongr
    exact div_le_self (by positivity) hz1
  · rw [hΓ, add_comm a z]
    congr 2
    unfold stirlingLog
    ring

theorem phi_expand_sector (A : Archimedean) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S : ℝ, ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧
      ∀ s w : ℂ, ‖s‖ ≤ S → 2 * |w.re| ≤ |w.im| → V ≤ |w.im| →
        ∃ E : ℂ, ‖E‖ ≤ C ∧ PhiK A α s w = C₀ * Complex.exp (Traw A α s w + E) := by
  obtain ⟨C₀, hC₀, hGa⟩ := gamma_affine_sector
  refine ⟨C₀, hC₀, fun S => ?_⟩
  set S' := max S 0 with hS'
  have hS'0 : 0 ≤ S' := le_max_right _ _
  set B : Fin A.r → ℝ := fun j => A.weight j * (1 + S') + ‖A.shift j‖ + 1 with hBdef
  have hB1 : ∀ j, 1 ≤ B j := fun j => by
    have := A.hw j
    simp only [hBdef]; nlinarith [norm_nonneg (A.shift j)]
  have hbN : ∀ j, bN A j ≠ 0 := fun j => by
    unfold bN; exact neg_ne_zero.mpr (div_ne_zero (A.hw j).ne' hd.ne')
  have hbD : ∀ j, bD A j ≠ 0 := fun j => by
    unfold bD; exact div_ne_zero (A.hw j).ne' hd.ne'
  obtain ⟨V₀, Cw, hV₀, hCw, hG0⟩ := hGa 1 1 le_rfl one_ne_zero
  choose Vn Cn hVn hCn hGn using fun j => hGa (B j) (bN A j) (hB1 j) (hbN j)
  choose Vd Cd hVd hCd hGd using fun j => hGa (B j) (bD A j) (hB1 j) (hbD j)
  refine ⟨V₀ + ∑ j, (Vn j + Vd j), Cw + ∑ j, (Cn j + Cd j), by
    have : 0 ≤ ∑ j, (Vn j + Vd j) := Finset.sum_nonneg fun j _ => (add_pos (hVn j) (hVd j)).le
    linarith, by
    have : 0 ≤ ∑ j, (Cn j + Cd j) := Finset.sum_nonneg fun j _ => add_nonneg (hCn j) (hCd j)
    linarith, fun s w hs hre him => ?_⟩
  have hVsum : ∀ j, Vn j + Vd j ≤ ∑ j, (Vn j + Vd j) := fun j =>
    Finset.single_le_sum (f := fun j => Vn j + Vd j)
      (fun j _ => (add_pos (hVn j) (hVd j)).le) (Finset.mem_univ j)
  have hsum0 : 0 ≤ ∑ j, (Vn j + Vd j) := Finset.sum_nonneg fun j _ => (add_pos (hVn j) (hVd j)).le
  have him0 : V₀ ≤ |w.im| := by linarith
  have himn : ∀ j, Vn j ≤ |w.im| := fun j => by linarith [hVsum j, hVd j]
  have himd : ∀ j, Vd j ≤ |w.im| := fun j => by linarith [hVsum j, hVn j]
  obtain ⟨E₀, hE₀, hΓ0⟩ := hG0 0 w (by simp) hre him0
  have hs' : ‖s‖ ≤ S' := hs.trans (le_max_left _ _)
  choose En hEn hΓn using fun j => hGn j (numA A s j) w (norm_numA_le A hs' j) hre (himn j)
  choose Ed hEd hΓd using fun j => hGd j (denA A s j) w (norm_denA_le A hs' j) hre (himd j)
  have hw0 : w ≠ 0 := by
    intro h; rw [h, Complex.zero_im, abs_zero] at him; linarith
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨E₀ + ∑ j, (En j - Ed j), ?_, ?_⟩
  · calc ‖E₀ + ∑ j, (En j - Ed j)‖ ≤ ‖E₀‖ + ∑ j, (‖En j‖ + ‖Ed j‖) := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sub_le _ _)
      _ ≤ Cw + ∑ j, (Cn j + Cd j) :=
          add_le_add hE₀ (Finset.sum_le_sum fun j _ => add_le_add (hEn j) (hEd j))
  · have hnum : ∀ j, (A.weight j : ℂ) * (1 - (s + w / A.degree)) + conj (A.shift j) =
        numA A s j + (bN A j : ℂ) * w := fun j => by
      unfold numA bN; push_cast; field_simp; ring
    have hden : ∀ j, (A.weight j : ℂ) * (s + w / A.degree) + A.shift j =
        denA A s j + (bD A j : ℂ) * w := fun j => by
      unfold denA bD; push_cast; field_simp; ring
    have hC0 : (C₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₀.ne'
    have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
    unfold PhiK Rt
    simp only [hnum, hden]
    rw [Finset.prod_congr rfl fun j _ => by rw [hΓn j, hΓd j], prod_ratio_exp hC0]
    have hg0 : Complex.Gamma w = C₀ * Complex.exp ((w - 1 / 2) * Complex.log w - w + E₀) := by
      simpa using hΓ0
    rw [hg0, Complex.cpow_def_of_ne_zero hQ, ← Complex.ofReal_log A.hQ.le]
    unfold Traw
    rw [mul_assoc (C₀ : ℂ), mul_assoc (C₀ : ℂ), mul_assoc (C₀ : ℂ)]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have e2 : ∑ j, ((numA A s j + (bN A j : ℂ) * w - 1 / 2) * Complex.log ((bN A j : ℂ) * w) -
        (bN A j : ℂ) * w + En j - ((denA A s j + (bD A j : ℂ) * w - 1 / 2) *
          Complex.log ((bD A j : ℂ) * w) - (bD A j : ℂ) * w + Ed j)) =
        ∑ j, ((numA A s j + (bN A j : ℂ) * w - 1 / 2) * Complex.log ((bN A j : ℂ) * w) -
          (bN A j : ℂ) * w - ((denA A s j + (bD A j : ℂ) * w - 1 / 2) *
            Complex.log ((bD A j : ℂ) * w) - (bD A j : ℂ) * w)) + ∑ j, (En j - Ed j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, log_two_pi_alpha_I hα]
    ring

theorem phi_sector_upper (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S : ℝ, ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧
      ∀ s w : ℂ, ‖s‖ ≤ S → 2 * |w.re| ≤ |w.im| → V ≤ w.im →
        ∃ E : ℂ, ‖E‖ ≤ C ∧ PhiK A α s w = C₀ * Complex.exp (cstU A s - betaS A s * Complex.log w + E) := by
  obtain ⟨C₀, hC₀, h⟩ := phi_expand_sector A hd hα
  refine ⟨C₀, hC₀, fun S => ?_⟩
  obtain ⟨V,C,hV,hC,h'⟩ := h S
  refine ⟨V,C,hV,hC,fun s w hs hre him => ?_⟩
  have hp : 0 < w.im := hV.trans_le him
  obtain ⟨E,hE,hΦ⟩ := h' s w hs hre (by rwa [abs_of_pos hp])
  exact ⟨E,hE,by rw [hΦ,traw_upper A hθ hd hα s hp]⟩

theorem phi_sector_bound (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree)
    {α : ℝ} (hα : 0 < α) (S : ℝ) : ∃ V M B : ℝ, 1 ≤ V ∧ 0 ≤ M ∧ 0 ≤ B ∧
      ∀ s w : ℂ, ‖s‖ ≤ S → 2 * |w.re| ≤ |w.im| → V ≤ w.im →
        ‖PhiK A α s w‖ ≤ M * ‖w‖ ^ B := by
  obtain ⟨C₀,hC₀,h⟩ := phi_sector_upper A hθ hd hα
  obtain ⟨V,C,hV,hC,h'⟩ := h S
  obtain ⟨M,hM⟩ := exists_re_bound (continuous_cstU A) S
  set B := A.degree * (max S 0 + 1) + 1 with hB
  refine ⟨max V 1,C₀ * Real.exp (M+C+π*B),B,le_max_right _ _,by positivity,by positivity,fun s w hs hre him => ?_⟩
  have hw₁ : 1 ≤ ‖w‖ := by linarith [Complex.abs_im_le_norm w,le_abs_self w.im,le_max_right V (1:ℝ)]
  have hw₀ : w ≠ 0 := by intro he; rw [he,norm_zero] at hw₁; linarith
  obtain ⟨E,hE,hφ⟩ := h' s w hs hre ((le_max_left _ _).trans him)
  have hβr : -(betaS A s).re ≤ B := by
    have hS : ‖s‖ ≤ max S 0 := hs.trans (le_max_left _ _)
    simp only [betaS,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.div_re,Complex.one_re]
    norm_num
    rw [hB]
    have h := Complex.abs_re_le_norm s
    have h' := neg_abs_le s.re
    nlinarith [mul_le_mul_of_nonneg_left (show -s.re ≤ max S 0 by linarith) hd.le]
  have hβi : |(betaS A s).im| ≤ B := by
    have h := abs_im_betaS_le A hd hs
    exact h.trans (by rw [hB]; nlinarith [mul_le_mul_of_nonneg_left (le_max_left S 0) hd.le])
  have hφ' : PhiK A α s w = (C₀ : ℂ) * Complex.exp (cstU A s) * w ^ (-betaS A s) * Complex.exp E := by
    rw [hφ,Complex.cpow_def_of_ne_zero hw₀,Complex.exp_add,Complex.exp_sub, div_eq_mul_inv, ← Complex.exp_neg]
    ring_nf
  rw [hφ',norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC₀,Complex.norm_exp,
    Complex.norm_exp]
  have hpow := norm_cpow_neg_le (β := betaS A s) hw₀
  have harg : ‖w ^ (-betaS A s)‖ ≤ ‖w‖ ^ B * Real.exp (π * B) :=
    hpow.trans (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hw₁ hβr)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hβi pi_pos.le)) (by positivity) (by positivity))
  calc _ ≤ C₀ * Real.exp M * (‖w‖ ^ B * Real.exp (π*B)) * Real.exp C := by
        gcongr
        · exact hM s hs
        · exact le_trans (Complex.re_le_norm E) hE
    _ = _ := by rw [Real.exp_add,Real.exp_add]; ring

end Selberg.GapTwo.Std

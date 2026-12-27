module

public import SelbergOrthogonality.GapTwo.StdStirling
public import SelbergOrthogonality.GapTwo.Defs

@[expose] public section

noncomputable section

open Real Finset
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

def numA (A : Archimedean) (s : ℂ) (j : Fin A.r) : ℂ := A.weight j * (1 - s) + conj (A.shift j)

def denA (A : Archimedean) (s : ℂ) (j : Fin A.r) : ℂ := A.weight j * s + A.shift j

def Rt (A : Archimedean) (u : ℂ) : ℂ :=
  (A.Q : ℂ) ^ (1 - 2 * u) * ∏ j, (Complex.Gamma (A.weight j * (1 - u) + conj (A.shift j)) *
    (Complex.Gamma (A.weight j * u + A.shift j))⁻¹)

def betaS (A : Archimedean) (s : ℂ) : ℂ := A.degree * s - (A.degree - 1) / 2

def lw (A : Archimedean) (j : Fin A.r) : ℝ := Real.log (A.weight j / A.degree)

def cstU (A : Archimedean) (s : ℂ) : ℂ :=
  (1 - 2 * s) * Real.log A.Q +
    ∑ j, ((numA A s j - 1 / 2) * (lw A j - π * Complex.I) - (denA A s j - 1 / 2) * lw A j)

def cstL (A : Archimedean) (s : ℂ) : ℂ :=
  (1 - 2 * s) * Real.log A.Q +
    ∑ j, ((numA A s j - 1 / 2) * (lw A j + π * Complex.I) - (denA A s j - 1 / 2) * lw A j)

def PhiK (A : Archimedean) (α : ℝ) (s w : ℂ) : ℂ :=
  Complex.Gamma w * Complex.exp (-(w * Complex.log (2 * π * α * Complex.I))) *
    Complex.exp (w / A.degree * Real.log (nAlpha A α)) * Rt A (s + w / A.degree)

theorem sum_weight (A : Archimedean) : ∑ j, (A.weight j : ℂ) = (A.degree : ℂ) / 2 := by
  unfold Archimedean.degree
  push_cast
  ring

theorem sum_conj_sub (A : Archimedean) (hθ : theta A = 0) :
    ∑ j, (conj (A.shift j) - A.shift j) = 0 := by
  have h : ∑ j, (A.shift j).im = 0 := by unfold theta at hθ; linarith
  have e : ∀ j, conj (A.shift j) - A.shift j = -(2 * (A.shift j).im : ℝ) * Complex.I := by
    intro j
    apply Complex.ext
    · simp [Complex.conj_re]
    · simp [Complex.conj_im]; ring
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_mul]
  have h2 : ∑ j, (-(((2 * (A.shift j).im : ℝ)) : ℂ)) = 0 := by
    rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum, h, mul_zero,
      Complex.ofReal_zero, neg_zero]
  rw [h2, zero_mul]

theorem log_nAlpha (A : Archimedean) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α) :
    Real.log (nAlpha A α) = A.degree * Real.log (2 * π * α) + 2 * Real.log A.Q +
      2 * ∑ j, A.weight j * lw A j := by
  have hQ := A.hQ
  have hw := A.hw
  have hprod : 0 < ∏ j, (A.weight j) ^ (2 * A.weight j) :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hw j) _
  unfold nAlpha cond
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hprod.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow hd, Real.log_rpow hα, Real.log_pow,
    Real.log_prod (fun j _ => (Real.rpow_pos_of_pos (hw j) _).ne'),
    Real.log_mul (by positivity) hα.ne', Real.log_mul (by norm_num) pi_pos.ne']
  have hlw : ∀ j, A.weight j * lw A j = A.weight j * Real.log (A.weight j) - A.weight j * Real.log A.degree := by
    intro j; unfold lw; rw [Real.log_div (hw j).ne' hd.ne']; ring
  rw [Finset.sum_congr rfl fun j _ => hlw j, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun j _ => Real.log_rpow (hw j) _]
  have hsum : ∑ j, A.weight j = A.degree / 2 := by unfold Archimedean.degree; ring
  rw [hsum]
  have : ∑ j, 2 * A.weight j * Real.log (A.weight j) = 2 * ∑ j, A.weight j * Real.log (A.weight j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  push_cast
  ring_nf

theorem log_two_pi_alpha_I {α : ℝ} (hα : 0 < α) :
    Complex.log (2 * π * α * Complex.I) = Real.log (2 * π * α) + π / 2 * Complex.I := by
  have h : (2 * π * α * Complex.I : ℂ) = ((2 * π * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.log_ofReal_mul (by positivity) Complex.I_ne_zero, Complex.log_I]

def termU (A : Archimedean) (s w Lw : ℂ) (j : Fin A.r) : ℂ :=
  (numA A s j + (-(A.weight j / A.degree : ℝ)) * w - 1 / 2) * (lw A j + Lw - π * Complex.I) -
    (-(A.weight j / A.degree : ℝ)) * w -
    ((denA A s j + (A.weight j / A.degree : ℝ) * w - 1 / 2) * (lw A j + Lw) -
      (A.weight j / A.degree : ℝ) * w)

def termL (A : Archimedean) (s w Lw : ℂ) (j : Fin A.r) : ℂ :=
  (numA A s j + (-(A.weight j / A.degree : ℝ)) * w - 1 / 2) * (lw A j + Lw + π * Complex.I) -
    (-(A.weight j / A.degree : ℝ)) * w -
    ((denA A s j + (A.weight j / A.degree : ℝ) * w - 1 / 2) * (lw A j + Lw) -
      (A.weight j / A.degree : ℝ) * w)

theorem sum_num_sub_den (A : Archimedean) (s : ℂ) :
    ∑ j, (numA A s j - denA A s j) =
      (1 - 2 * s) * ∑ j, (A.weight j : ℂ) + ∑ j, (conj (A.shift j) - A.shift j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold numA denA
  ring

theorem exp_identity_upper (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ}
    (hα : 0 < α) (s w Lw : ℂ) :
    ((w - 1 / 2) * Lw - w) - w * (Real.log (2 * π * α) + π / 2 * Complex.I) +
      w / A.degree * (Real.log (nAlpha A α) : ℂ) + (1 - 2 * (s + w / A.degree)) * (Real.log A.Q : ℂ) +
      ∑ j, termU A s w Lw j = cstU A s - betaS A s * Lw := by
  have hd0 : (A.degree : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h5 : (A.degree : ℂ) * (A.degree : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hd0
  have hsplit : ∑ j, termU A s w Lw j = ∑ j, ((numA A s j - 1 / 2) * (lw A j - π * Complex.I) -
      (denA A s j - 1 / 2) * lw A j) + (∑ j, (numA A s j - denA A s j)) * Lw +
      w * (A.degree : ℂ)⁻¹ * ((2 + π * Complex.I) * ∑ j, (A.weight j : ℂ) -
        2 * ∑ j, (A.weight j : ℂ) * lw A j) -
      2 * w * Lw * (A.degree : ℂ)⁻¹ * ∑ j, (A.weight j : ℂ) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold termU
    push_cast
    ring
  have h1 := sum_num_sub_den A s
  have h2 := sum_conj_sub A hθ
  have h3 := sum_weight A
  have h4 : (Real.log (nAlpha A α) : ℂ) = A.degree * Real.log (2 * π * α) + 2 * Real.log A.Q +
      2 * ∑ j, (A.weight j : ℂ) * lw A j := by
    rw [log_nAlpha A hd hα]; push_cast; ring
  rw [hsplit]
  unfold cstU betaS
  linear_combination Lw * h1 + Lw * h2 +
    ((1 - 2 * s) * Lw + w * (A.degree : ℂ)⁻¹ * (2 + π * Complex.I) -
      2 * w * Lw * (A.degree : ℂ)⁻¹) * h3 + w * (A.degree : ℂ)⁻¹ * h4 +
    (w * Real.log (2 * π * α) + w * (2 + π * Complex.I) / 2 - w * Lw) * h5

theorem exp_identity_lower (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ}
    (hα : 0 < α) (s w Lw : ℂ) :
    ((w - 1 / 2) * Lw - w) - w * (Real.log (2 * π * α) + π / 2 * Complex.I) +
      w / A.degree * (Real.log (nAlpha A α) : ℂ) + (1 - 2 * (s + w / A.degree)) * (Real.log A.Q : ℂ) +
      ∑ j, termL A s w Lw j = cstL A s - betaS A s * Lw - π * Complex.I * w := by
  have hd0 : (A.degree : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h5 : (A.degree : ℂ) * (A.degree : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hd0
  have hsplit : ∑ j, termL A s w Lw j = ∑ j, ((numA A s j - 1 / 2) * (lw A j + π * Complex.I) -
      (denA A s j - 1 / 2) * lw A j) + (∑ j, (numA A s j - denA A s j)) * Lw +
      w * (A.degree : ℂ)⁻¹ * ((2 - π * Complex.I) * ∑ j, (A.weight j : ℂ) -
        2 * ∑ j, (A.weight j : ℂ) * lw A j) -
      2 * w * Lw * (A.degree : ℂ)⁻¹ * ∑ j, (A.weight j : ℂ) := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold termL
    push_cast
    ring
  have h1 := sum_num_sub_den A s
  have h2 := sum_conj_sub A hθ
  have h3 := sum_weight A
  have h4 : (Real.log (nAlpha A α) : ℂ) = A.degree * Real.log (2 * π * α) + 2 * Real.log A.Q +
      2 * ∑ j, (A.weight j : ℂ) * lw A j := by
    rw [log_nAlpha A hd hα]; push_cast; ring
  rw [hsplit]
  unfold cstL betaS
  linear_combination Lw * h1 + Lw * h2 +
    ((1 - 2 * s) * Lw + w * (A.degree : ℂ)⁻¹ * (2 - π * Complex.I) -
      2 * w * Lw * (A.degree : ℂ)⁻¹) * h3 + w * (A.degree : ℂ)⁻¹ * h4 +
    (w * Real.log (2 * π * α) + w * (2 - π * Complex.I) / 2 - w * Lw) * h5

def bN (A : Archimedean) (j : Fin A.r) : ℝ := -(A.weight j / A.degree)

def bD (A : Archimedean) (j : Fin A.r) : ℝ := A.weight j / A.degree

def Traw (A : Archimedean) (α : ℝ) (s w : ℂ) : ℂ :=
  ((w - 1 / 2) * Complex.log w - w) - w * (Real.log (2 * π * α) + π / 2 * Complex.I) +
    w / A.degree * (Real.log (nAlpha A α) : ℂ) + (1 - 2 * (s + w / A.degree)) * (Real.log A.Q : ℂ) +
    ∑ j, ((numA A s j + (bN A j : ℂ) * w - 1 / 2) * Complex.log ((bN A j : ℂ) * w) - (bN A j : ℂ) * w -
      ((denA A s j + (bD A j : ℂ) * w - 1 / 2) * Complex.log ((bD A j : ℂ) * w) - (bD A j : ℂ) * w))

theorem prod_ratio_exp {r : ℕ} {C₀ : ℂ} (hC₀ : C₀ ≠ 0) (p q : Fin r → ℂ) :
    ∏ j, (C₀ * Complex.exp (p j) * (C₀ * Complex.exp (q j))⁻¹) = Complex.exp (∑ j, (p j - q j)) := by
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_sub]
  field_simp

theorem norm_numA_le (A : Archimedean) {s : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) (j : Fin A.r) :
    ‖numA A s j‖ ≤ A.weight j * (1 + S) + ‖A.shift j‖ + 1 := by
  unfold numA
  have hw := A.hw j
  calc ‖(A.weight j : ℂ) * (1 - s) + conj (A.shift j)‖
      ≤ ‖(A.weight j : ℂ) * (1 - s)‖ + ‖conj (A.shift j)‖ := norm_add_le _ _
    _ ≤ A.weight j * (1 + S) + ‖A.shift j‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, Complex.norm_conj]
        gcongr
        exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    _ ≤ _ := by linarith

theorem norm_denA_le (A : Archimedean) {s : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) (j : Fin A.r) :
    ‖denA A s j‖ ≤ A.weight j * (1 + S) + ‖A.shift j‖ + 1 := by
  unfold denA
  have hw := A.hw j
  have hS : 0 ≤ S := (norm_nonneg s).trans hs
  calc ‖(A.weight j : ℂ) * s + A.shift j‖ ≤ ‖(A.weight j : ℂ) * s‖ + ‖A.shift j‖ := norm_add_le _ _
    _ ≤ A.weight j * (1 + S) + ‖A.shift j‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw]
        gcongr
        linarith
    _ ≤ _ := by linarith

theorem phi_expand (A : Archimedean) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S X : ℝ, 0 ≤ X → ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧
      ∀ s w : ℂ, ‖s‖ ≤ S → |w.re| ≤ X → V ≤ |w.im| →
        ∃ E : ℂ, ‖E‖ ≤ C / ‖w‖ ∧ PhiK A α s w = C₀ * Complex.exp (Traw A α s w + E) := by
  obtain ⟨C₀, hC₀, hGa⟩ := gamma_affine
  refine ⟨C₀, hC₀, fun S X hX => ?_⟩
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
  obtain ⟨V₀, Cw, hV₀, hCw, hG0⟩ := hGa 1 X 1 le_rfl hX one_ne_zero
  choose Vn Cn hVn hCn hGn using fun j => hGa (B j) X (bN A j) (hB1 j) hX (hbN j)
  choose Vd Cd hVd hCd hGd using fun j => hGa (B j) X (bD A j) (hB1 j) hX (hbD j)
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
      _ ≤ Cw / ‖w‖ + ∑ j, (Cn j / ‖w‖ + Cd j / ‖w‖) :=
          add_le_add hE₀ (Finset.sum_le_sum fun j _ => add_le_add (hEn j) (hEd j))
      _ = (Cw + ∑ j, (Cn j + Cd j)) / ‖w‖ := by
          rw [add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by rw [add_div]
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

theorem log_bN_upper (A : Archimedean) (hd : 0 < A.degree) (j : Fin A.r) {w : ℂ} (hw : 0 < w.im) :
    Complex.log ((bN A j : ℂ) * w) = lw A j + Complex.log w - π * Complex.I := by
  have hw0 : -w ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e : (bN A j : ℂ) * w = ((A.weight j / A.degree : ℝ) : ℂ) * (-w) := by
    unfold bN; push_cast; ring
  rw [e, log_real_mul_pos (div_pos (A.hw j) hd) hw0, log_neg_of_im_pos hw]
  unfold lw; ring

theorem log_bN_lower (A : Archimedean) (hd : 0 < A.degree) (j : Fin A.r) {w : ℂ} (hw : w.im < 0) :
    Complex.log ((bN A j : ℂ) * w) = lw A j + Complex.log w + π * Complex.I := by
  have hw0 : -w ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have e : (bN A j : ℂ) * w = ((A.weight j / A.degree : ℝ) : ℂ) * (-w) := by
    unfold bN; push_cast; ring
  rw [e, log_real_mul_pos (div_pos (A.hw j) hd) hw0, log_neg_of_im_neg hw]
  unfold lw; ring

theorem log_bD (A : Archimedean) (hd : 0 < A.degree) (j : Fin A.r) {w : ℂ} (hw : w ≠ 0) :
    Complex.log ((bD A j : ℂ) * w) = lw A j + Complex.log w := by
  unfold bD lw
  exact log_real_mul_pos (div_pos (A.hw j) hd) hw

theorem traw_upper (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α)
    (s : ℂ) {w : ℂ} (hw : 0 < w.im) :
    Traw A α s w = cstU A s - betaS A s * Complex.log w := by
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at hw; exact lt_irrefl _ hw
  rw [← exp_identity_upper A hθ hd hα s w (Complex.log w)]
  unfold Traw
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [log_bN_upper A hd j hw, log_bD A hd j hw0]
  unfold termU bN bD
  push_cast
  ring

theorem traw_lower (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α)
    (s : ℂ) {w : ℂ} (hw : w.im < 0) :
    Traw A α s w = cstL A s - betaS A s * Complex.log w - π * Complex.I * w := by
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_im] at hw; exact lt_irrefl _ hw
  rw [← exp_identity_lower A hθ hd hα s w (Complex.log w)]
  unfold Traw
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [log_bN_lower A hd j hw, log_bD A hd j hw0]
  unfold termL bN bD
  push_cast
  ring

theorem phi_upper (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S X : ℝ, 0 ≤ X → ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧
      ∀ s w : ℂ, ‖s‖ ≤ S → |w.re| ≤ X → V ≤ w.im →
        ∃ E : ℂ, ‖E‖ ≤ C / ‖w‖ ∧
          PhiK A α s w = C₀ * Complex.exp (cstU A s - betaS A s * Complex.log w + E) := by
  obtain ⟨C₀, hC₀, h⟩ := phi_expand A hd hα
  refine ⟨C₀, hC₀, fun S X hX => ?_⟩
  obtain ⟨V, C, hV, hC, h'⟩ := h S X hX
  refine ⟨V, C, hV, hC, fun s w hs hre him => ?_⟩
  have hpos : 0 < w.im := hV.trans_le him
  obtain ⟨E, hE, hΦ⟩ := h' s w hs hre (by rw [abs_of_pos hpos]; exact him)
  exact ⟨E, hE, by rw [hΦ, traw_upper A hθ hd hα s hpos]⟩

theorem phi_lower (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ} (hα : 0 < α) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S X : ℝ, 0 ≤ X → ∃ V C : ℝ, 0 < V ∧ 0 ≤ C ∧
      ∀ s w : ℂ, ‖s‖ ≤ S → |w.re| ≤ X → w.im ≤ -V →
        ∃ E : ℂ, ‖E‖ ≤ C / ‖w‖ ∧ PhiK A α s w =
          C₀ * Complex.exp (cstL A s - betaS A s * Complex.log w - π * Complex.I * w + E) := by
  obtain ⟨C₀, hC₀, h⟩ := phi_expand A hd hα
  refine ⟨C₀, hC₀, fun S X hX => ?_⟩
  obtain ⟨V, C, hV, hC, h'⟩ := h S X hX
  refine ⟨V, C, hV, hC, fun s w hs hre him => ?_⟩
  have hneg : w.im < 0 := by linarith
  obtain ⟨E, hE, hΦ⟩ := h' s w hs hre (by rw [abs_of_neg hneg]; linarith)
  exact ⟨E, hE, by rw [hΦ, traw_lower A hθ hd hα s hneg]⟩

def cLine : ℝ := -9 / 2

def wline (v : ℝ) : ℂ := (cLine : ℂ) + v * Complex.I

theorem wline_re (v : ℝ) : (wline v).re = cLine := by simp [wline]

theorem wline_im (v : ℝ) : (wline v).im = v := by simp [wline]

theorem one_le_norm_wline (v : ℝ) : 1 ≤ ‖wline v‖ := by
  have h := Complex.abs_re_le_norm (wline v)
  rw [wline_re, cLine] at h
  norm_num at h
  linarith

theorem abs_le_norm_wline (v : ℝ) : |v| ≤ ‖wline v‖ := by
  have h := Complex.abs_im_le_norm (wline v)
  rwa [wline_im] at h

theorem wline_ne_zero (v : ℝ) : wline v ≠ 0 := by
  intro h; have := one_le_norm_wline v; rw [h, norm_zero] at this; norm_num at this

theorem norm_cpow_neg_le {w β : ℂ} (hw : w ≠ 0) :
    ‖w ^ (-β)‖ ≤ ‖w‖ ^ (-β.re) * Real.exp (π * |β.im|) := by
  rw [Complex.norm_cpow_of_ne_zero hw, div_eq_mul_inv, ← Real.exp_neg, Complex.neg_re, Complex.neg_im]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h1 := Complex.abs_arg_le_pi w
  have h2 : -(w.arg * -β.im) ≤ |w.arg| * |β.im| := by
    rw [mul_neg, neg_neg, ← abs_mul]; exact le_abs_self _
  nlinarith [abs_nonneg β.im]

theorem continuous_cstU (A : Archimedean) : Continuous (cstU A) := by
  unfold cstU numA denA
  fun_prop

theorem continuous_cstL (A : Archimedean) : Continuous (cstL A) := by
  unfold cstL numA denA
  fun_prop

theorem exists_re_bound {f : ℂ → ℂ} (hf : Continuous f) (S : ℝ) :
    ∃ M : ℝ, ∀ s : ℂ, ‖s‖ ≤ S → (f s).re ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) S).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun s hs => (Complex.re_le_norm _).trans (hM s ?_)⟩
  rwa [Metric.mem_closedBall, dist_zero_right]

theorem abs_im_betaS_le (A : Archimedean) (hd : 0 < A.degree) {s : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) :
    |(betaS A s).im| ≤ A.degree * S := by
  have : (betaS A s).im = A.degree * s.im := by simp [betaS]
  rw [this, abs_mul, abs_of_pos hd]
  exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm s).trans hs) hd.le

theorem phi_line_upper (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ}
    (hα : 0 < α) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ S : ℝ, ∃ V K : ℝ, 0 < V ∧ 0 ≤ K ∧
      ∀ s : ℂ, ‖s‖ ≤ S → ∀ v : ℝ, V ≤ v →
        ‖PhiK A α s (wline v) - C₀ * Complex.exp (cstU A s) * wline v ^ (-betaS A s)‖ ≤
          K * ‖wline v‖ ^ (-(betaS A s).re - 1) := by
  obtain ⟨C₀, hC₀, h⟩ := phi_upper A hθ hd hα
  refine ⟨C₀, hC₀, fun S => ?_⟩
  obtain ⟨V, C, hV, hC, h'⟩ := h S (9 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_re_bound (continuous_cstU A) S
  refine ⟨max V (C + 1), C₀ * Real.exp M * Real.exp (π * (A.degree * S)) * (2 * C),
    lt_max_of_lt_left hV, by positivity, fun s hs v hv => ?_⟩
  have hw0 := wline_ne_zero v
  have hre : |(wline v).re| ≤ 9 / 2 := by rw [wline_re, cLine]; norm_num
  obtain ⟨E, hE, hΦ⟩ := h' s (wline v) hs hre (by rw [wline_im]; exact (le_max_left _ _).trans hv)
  have hwn : C + 1 ≤ ‖wline v‖ := ((le_max_right _ _).trans hv).trans
    ((le_abs_self v).trans (abs_le_norm_wline v))
  have hwpos : 0 < ‖wline v‖ := by linarith [one_le_norm_wline v]
  have hE1 : ‖E‖ ≤ 1 := hE.trans ((div_le_one hwpos).mpr (by linarith))
  have hdiff : PhiK A α s (wline v) - C₀ * Complex.exp (cstU A s) * wline v ^ (-betaS A s) =
      C₀ * Complex.exp (cstU A s) * wline v ^ (-betaS A s) * (Complex.exp E - 1) := by
    rw [hΦ, Complex.cpow_def_of_ne_zero hw0, Complex.exp_add, sub_eq_add_neg (cstU A s),
      Complex.exp_add]
    ring_nf
  rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC₀,
    Complex.norm_exp]
  have h1 : Real.exp (cstU A s).re ≤ Real.exp M := Real.exp_le_exp.mpr (hM s hs)
  have h2 := norm_cpow_neg_le (β := betaS A s) hw0
  have h3 : Real.exp (π * |(betaS A s).im|) ≤ Real.exp (π * (A.degree * S)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_im_betaS_le A hd hs) pi_pos.le)
  have h4 : ‖Complex.exp E - 1‖ ≤ 2 * C / ‖wline v‖ :=
    (Complex.norm_exp_sub_one_le hE1).trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hE (by norm_num))
  have hpow : ‖wline v‖ ^ (-(betaS A s).re - 1) = ‖wline v‖ ^ (-(betaS A s).re) / ‖wline v‖ :=
    Real.rpow_sub_one hwpos.ne' _
  rw [hpow]
  calc C₀ * Real.exp (cstU A s).re * ‖wline v ^ (-betaS A s)‖ * ‖Complex.exp E - 1‖
      ≤ C₀ * Real.exp M * (‖wline v‖ ^ (-(betaS A s).re) * Real.exp (π * (A.degree * S))) *
          (2 * C / ‖wline v‖) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = C₀ * Real.exp M * Real.exp (π * (A.degree * S)) * (2 * C) *
          (‖wline v‖ ^ (-(betaS A s).re) / ‖wline v‖) := by ring

theorem phi_line_lower (A : Archimedean) (hθ : theta A = 0) (hd : 0 < A.degree) {α : ℝ}
    (hα : 0 < α) (S : ℝ) : ∃ V K : ℝ, 0 < V ∧ 0 ≤ K ∧
      ∀ s : ℂ, ‖s‖ ≤ S → ∀ v : ℝ, v ≤ -V →
        ‖PhiK A α s (wline v)‖ ≤ K * Real.exp (-(π * |v|)) * ‖wline v‖ ^ (A.degree * (S + 1)) := by
  obtain ⟨C₀, hC₀, h⟩ := phi_lower A hθ hd hα
  obtain ⟨V, C, hV, hC, h'⟩ := h S (9 / 2) (by norm_num)
  obtain ⟨M, hM⟩ := exists_re_bound (continuous_cstL A) S
  refine ⟨max V (C + 1), C₀ * Real.exp M * Real.exp (π * (A.degree * S)) * Real.exp 1,
    lt_max_of_lt_left hV, by positivity, fun s hs v hv => ?_⟩
  have hw0 := wline_ne_zero v
  have hre : |(wline v).re| ≤ 9 / 2 := by rw [wline_re, cLine]; norm_num
  have hv' : v ≤ -V := hv.trans (neg_le_neg (le_max_left _ _))
  obtain ⟨E, hE, hΦ⟩ := h' s (wline v) hs hre (by rw [wline_im]; exact hv')
  have hvneg : v < 0 := by linarith
  have hwn : C + 1 ≤ ‖wline v‖ := by
    have : C + 1 ≤ |v| := by rw [abs_of_neg hvneg]; linarith [le_max_right V (C + 1)]
    exact this.trans (abs_le_norm_wline v)
  have hwpos : 0 < ‖wline v‖ := by linarith [one_le_norm_wline v]
  have hE1 : E.re ≤ 1 := (Complex.re_le_norm E).trans (hE.trans ((div_le_one hwpos).mpr (by linarith)))
  have hsplit : PhiK A α s (wline v) = C₀ * Complex.exp (cstL A s) * wline v ^ (-betaS A s) *
      Complex.exp (-(π * Complex.I * wline v)) * Complex.exp E := by
    rw [hΦ, Complex.cpow_def_of_ne_zero hw0]
    simp only [← Complex.exp_add, mul_assoc]
    congr 1
    ring_nf
  have hexpI : ‖Complex.exp (-(π * Complex.I * wline v))‖ = Real.exp (-(π * |v|)) := by
    rw [Complex.norm_exp, abs_of_neg hvneg]
    congr 1
    simp [wline, Complex.mul_re]
  have hβ : -(betaS A s).re ≤ A.degree * (S + 1) := by
    have hre' : (betaS A s).re = A.degree * s.re - (A.degree - 1) / 2 := by simp [betaS]
    have := Complex.abs_re_le_norm s
    rw [hre']
    nlinarith [neg_abs_le s.re]
  rw [hsplit, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hC₀, hexpI, Complex.norm_exp, Complex.norm_exp]
  have h1 : Real.exp (cstL A s).re ≤ Real.exp M := Real.exp_le_exp.mpr (hM s hs)
  have h2 := norm_cpow_neg_le (β := betaS A s) hw0
  have h3 : Real.exp (π * |(betaS A s).im|) ≤ Real.exp (π * (A.degree * S)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_im_betaS_le A hd hs) pi_pos.le)
  have h4 : ‖wline v‖ ^ (-(betaS A s).re) ≤ ‖wline v‖ ^ (A.degree * (S + 1)) :=
    Real.rpow_le_rpow_of_exponent_le (one_le_norm_wline v) hβ
  calc C₀ * Real.exp (cstL A s).re * ‖wline v ^ (-betaS A s)‖ * Real.exp (-(π * |v|)) * Real.exp E.re
      ≤ C₀ * Real.exp M * (‖wline v‖ ^ (A.degree * (S + 1)) * Real.exp (π * (A.degree * S))) *
          Real.exp (-(π * |v|)) * Real.exp 1 := by
        gcongr
        exact h2.trans (mul_le_mul h4 h3 (by positivity) (by positivity))
    _ = _ := by ring

end Selberg.GapTwo.Std

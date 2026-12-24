module

public import SelbergOrthogonality.GapTwo.StdCont

@[expose] public section

noncomputable section

open Real Finset MeasureTheory Filter Topology Set
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

def sZero (A : Archimedean) : ℝ := (A.degree + 1) / (2 * A.degree)

def domD (A : Archimedean) : Set ℂ :=
  {s : ℂ | sZero A - 1 / (4 * A.degree) < s.re} ∩ {s : ℂ | s.re < 3 / 2} ∩ {s : ℂ | |s.im| < 1}

theorem isOpen_domD (A : Archimedean) : IsOpen (domD A) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem domD_props (A : Archimedean) (hd1 : 1 < A.degree) {s : ℂ} (hs : s ∈ domD A) :
    3 / 4 < (betaS A s).re ∧ s.re ≤ 3 / 2 ∧ ‖s‖ ≤ 3 ∧ 0 < s.re := by
  have hd : 0 < A.degree := by linarith
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  change sZero A - 1 / (4 * A.degree) < s.re at h1
  change s.re < 3 / 2 at h2
  change |s.im| < 1 at h3
  have hz : sZero A - 1 / (4 * A.degree) = 1 / 2 + 1 / (4 * A.degree) := by
    unfold sZero; field_simp; ring
  have hpos : 0 < 1 / (4 * A.degree) := by positivity
  refine ⟨?_, h2.le, ?_, by linarith⟩
  · have hre : (betaS A s).re = A.degree * s.re - (A.degree - 1) / 2 := by simp [betaS]
    rw [hre]
    have : A.degree * (sZero A - 1 / (4 * A.degree)) = (A.degree + 1) / 2 - 1 / 4 := by
      unfold sZero; field_simp
    nlinarith
  · have := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith)] at this
    linarith

theorem differentiableAt_cstU (A : Archimedean) (s : ℂ) : DifferentiableAt ℂ (cstU A) s := by
  unfold cstU numA denA; fun_prop

theorem differentiable_cS (C₀ : ℝ) (A : Archimedean) : Differentiable ℂ (cS C₀ A) := fun s => by
  unfold cS; exact ((differentiableAt_cstU A s).cexp).const_mul _

theorem differentiable_betaS (A : Archimedean) : Differentiable ℂ (betaS A) := by
  unfold betaS; fun_prop

theorem differentiableAt_phi (A : Archimedean) (hd : 0 < A.degree) (hd2 : A.degree < 2) (α : ℝ)
    {s : ℂ} (hs : s.re ≤ 3 / 2) (t : ℝ) : DifferentiableAt ℂ (fun s => PhiK A α s (wline t)) s := by
  unfold PhiK
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.comp (g := Rt A) (f := fun s : ℂ => s + wline t / A.degree) s
    (differentiableAt_Rt A (re_shift_lt_one A hd hd2 hs t)) (by fun_prop)

theorem differentiable_wline_cpow (A : Archimedean) (t : ℝ) (c : ℂ) :
    Differentiable ℂ fun s => wline t ^ (-(betaS A s + c)) := fun s =>
  ((differentiable_betaS A s).add_const c).neg.const_cpow (Or.inl (wline_ne_zero t))

theorem cS_bound (C₀ : ℝ) (hC₀ : 0 < C₀) (A : Archimedean) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, ‖s‖ ≤ 3 → ‖cS C₀ A s‖ ≤ K := by
  obtain ⟨M, hM⟩ := exists_re_bound (continuous_cstU A) 3
  refine ⟨C₀ * Real.exp M, by positivity, fun s hs => ?_⟩
  unfold cS
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC₀, Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hM s hs)) hC₀.le

def eN (A : Archimedean) (α : ℝ) (n : ℕ) : ℝ := Real.exp (cLine / A.degree * rho A α n)

def Ij (A : Archimedean) (α V : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∫ t in Ioi V, wline t ^ (-(betaS A s + 1)) * En A α n t

theorem abs_im_betaS_domD (A : Archimedean) (hd1 : 1 < A.degree) (hd2 : A.degree < 2) {s : ℂ}
    (hs : s ∈ domD A) : |(betaS A s).im| ≤ 2 := by
  have : (betaS A s).im = A.degree * s.im := by simp [betaS]
  rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < A.degree)]
  have h3 : |s.im| < 1 := hs.2
  nlinarith [abs_nonneg s.im]

theorem pieces (A : Archimedean) (hθ : theta A = 0) (hd1 : 1 < A.degree) (hd2 : A.degree < 2)
    {α : ℝ} (hα : 0 < α) : ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ V K : ℝ, 1 ≤ V ∧ 0 ≤ K ∧ ∀ n : ℕ,
      (DifferentiableOn ℂ (Ap A α V n) (domD A) ∧ ∀ s ∈ domD A, ‖Ap A α V n s‖ ≤ K * eN A α n) ∧
      (DifferentiableOn ℂ (Bp C₀ A α V n) (domD A) ∧
        ∀ s ∈ domD A, ‖Bp C₀ A α V n s‖ ≤ K * eN A α n) ∧
      (DifferentiableOn ℂ (Ij A α V n) (domD A) ∧ ∀ s ∈ domD A, ‖Ij A α V n s‖ ≤ K * eN A α n) := by
  have hd : 0 < A.degree := by linarith
  obtain ⟨C₀, hC₀, hb⟩ := phi_bounds A hθ hd hd2 hα
  obtain ⟨V, M, B, hV, hM, hB, h⟩ := hb 3
  set bA : ℝ → ℝ := fun t => M * (Real.exp (π * V) + (1 + |t|) ^ B) * Real.exp (-(π * |t|)) with hbA
  have hbAint : Integrable bA := by
    have h1 := (std_integrable_exp_neg_abs (c := π) pi_pos).const_mul (M * Real.exp (π * V))
    have h2 := (std_integrable_poly_exp (c := π) (B := B) pi_pos).const_mul M
    refine (h1.add h2).congr (Eventually.of_forall fun t => ?_)
    simp only [hbA, Pi.add_apply]; ring
  set bW : ℝ → ℝ := fun t => ‖wline t‖ ^ (-(7 / 4 : ℝ)) with hbW
  have hbWint : IntegrableOn bW (Ioi V) := integrableOn_wline_rpow (by norm_num) hV
  set KA := ∫ t, bA t with hKA
  set KB := M * ∫ t in Ioi V, bW t with hKB
  set KI := Real.exp (π * 2) * ∫ t in Ioi V, bW t with hKI
  have hKA0 : 0 ≤ KA := integral_nonneg fun t => by simp only [hbA]; positivity
  have hW0 : 0 ≤ ∫ t in Ioi V, bW t := setIntegral_nonneg measurableSet_Ioi fun t _ => by
    simp only [hbW]; positivity
  have hen : ∀ n, 0 ≤ eN A α n := fun n => (Real.exp_pos _).le
  have bndA : ∀ n, ∀ s ∈ domD A, ∀ t ∈ Iic V, ‖PhiK A α s (wline t) * En A α n t‖ ≤ bA t * eN A α n := by
    intro n s hs t ht
    obtain ⟨-, hsre, hsS, -⟩ := domD_props A hd1 hs
    obtain ⟨hmid, hlow, -, -⟩ := h s hsS hsre
    rw [norm_mul, norm_En]
    refine mul_le_mul_of_nonneg_right ?_ (hen n)
    simp only [hbA]
    rcases le_or_gt |t| V with htV | htV
    · refine (hmid t htV).trans ?_
      have h1 : 1 ≤ Real.exp (π * V) * Real.exp (-(π * |t|)) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [pi_pos])
      have hX : 0 ≤ (1 + |t|) ^ B * Real.exp (-(π * |t|)) := by positivity
      calc M ≤ M * (Real.exp (π * V) * Real.exp (-(π * |t|))) := le_mul_of_one_le_right hM h1
        _ ≤ M * (Real.exp (π * V) + (1 + |t|) ^ B) * Real.exp (-(π * |t|)) := by
          nlinarith [mul_nonneg hM hX]
    · have ht' : t ≤ -V := by
        have := mem_Iic.mp ht
        rcases le_or_gt 0 t with h0 | h0
        · rw [abs_of_nonneg h0] at htV; linarith
        · rw [abs_of_neg h0] at htV; linarith
      refine (hlow t ht').trans ?_
      have : M * Real.exp (-(π * |t|)) * (1 + |t|) ^ B ≤
          M * (Real.exp (π * V) + (1 + |t|) ^ B) * Real.exp (-(π * |t|)) := by
        nlinarith [Real.exp_pos (-(π * |t|)), Real.exp_pos (π * V),
          mul_nonneg hM (Real.exp_pos (-(π * |t|))).le, mul_nonneg hM (Real.exp_pos (π * V)).le]
      exact this
  have bndB : ∀ n, ∀ s ∈ domD A, ∀ t ∈ Ioi V, ‖(PhiK A α s (wline t) - cS C₀ A s *
      wline t ^ (-betaS A s)) * En A α n t‖ ≤ M * bW t * eN A α n := by
    intro n s hs t ht
    obtain ⟨hβ, hsre, hsS, -⟩ := domD_props A hd1 hs
    obtain ⟨-, -, hup, -⟩ := h s hsS hsre
    rw [norm_mul, norm_En]
    refine mul_le_mul_of_nonneg_right ((hup t (le_of_lt (mem_Ioi.mp ht))).trans ?_) (hen n)
    simp only [hbW]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_norm_wline t)
      (by linarith)) hM
  have bndI : ∀ n, ∀ s ∈ domD A, ∀ t ∈ Ioi V, ‖wline t ^ (-(betaS A s + 1)) * En A α n t‖ ≤
      Real.exp (π * 2) * bW t * eN A α n := by
    intro n s hs t _
    obtain ⟨hβ, -, -, -⟩ := domD_props A hd1 hs
    have him := abs_im_betaS_domD A hd1 hd2 hs
    rw [norm_mul, norm_En]
    refine mul_le_mul_of_nonneg_right ((norm_wline_cpow_le (betaS A s + 1) t).trans ?_) (hen n)
    simp only [hbW, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    rw [mul_comm]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left him pi_pos.le))
      (Real.rpow_le_rpow_of_exponent_le (one_le_norm_wline t) (by linarith)) (by positivity)
      (by positivity)
  have hV0 : (0 : ℝ) ≤ V := by linarith
  have hKB0 : 0 ≤ KB := mul_nonneg hM hW0
  have hKI0 : 0 ≤ KI := mul_nonneg (Real.exp_pos _).le hW0
  refine ⟨C₀, hC₀, V, KA + KB + KI, hV, by positivity, fun n => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · unfold Ap
    refine differentiableOn_integral_of_dominated_ae (μ := volume.restrict (Iic V)) (isOpen_domD A)
      (b := fun t => bA t * eN A α n) (hbAint.integrableOn.mul_const _) (fun s hs => ?_)
      (fun t s hs => ?_) ((ae_restrict_iff' measurableSet_Iic).mpr
        (Eventually.of_forall fun t ht s hs => bndA n s hs t ht))
    · exact ((continuous_phi_t A hd hd2 α (domD_props A hd1 hs).2.1).mul
        (continuous_En A α n)).aestronglyMeasurable
    · exact ((differentiableAt_phi A hd hd2 α (domD_props A hd1 hs).2.1 t).mul_const _).differentiableWithinAt
  · intro s hs
    unfold Ap
    calc ‖∫ t in Iic V, PhiK A α s (wline t) * En A α n t‖ ≤ ∫ t in Iic V, bA t * eN A α n :=
          norm_integral_le_of_norm_le (hbAint.integrableOn.mul_const _)
            ((ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => bndA n s hs t ht))
      _ = (∫ t in Iic V, bA t) * eN A α n := integral_mul_const _ _
      _ ≤ KA * eN A α n := mul_le_mul_of_nonneg_right (setIntegral_le_integral hbAint
          (Eventually.of_forall fun t => by simp only [hbA]; positivity)) (hen n)
      _ ≤ (KA + KB + KI) * eN A α n := mul_le_mul_of_nonneg_right (by linarith) (hen n)
  · unfold Bp
    refine differentiableOn_integral_of_dominated_ae (μ := volume.restrict (Ioi V)) (isOpen_domD A)
      (b := fun t => M * bW t * eN A α n) ((hbWint.const_mul M).mul_const _) (fun s hs => ?_)
      (fun t s hs => ?_) ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t ht s hs => bndB n s hs t ht))
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      exact (((continuous_phi_t A hd hd2 α (domD_props A hd1 hs).2.1).continuousOn.sub
        (continuousOn_const.mul (continuousOn_wline_cpow _ hV0))).mul (continuous_En A α n).continuousOn)
    · refine (DifferentiableAt.mul_const ?_ _).differentiableWithinAt
      exact (differentiableAt_phi A hd hd2 α (domD_props A hd1 hs).2.1 t).sub
        ((differentiable_cS C₀ A s).mul ((differentiable_betaS A s).neg.const_cpow
          (Or.inl (wline_ne_zero t))))
  · intro s hs
    unfold Bp
    calc ‖∫ t in Ioi V, (PhiK A α s (wline t) - cS C₀ A s * wline t ^ (-betaS A s)) * En A α n t‖
        ≤ ∫ t in Ioi V, M * bW t * eN A α n :=
          norm_integral_le_of_norm_le ((hbWint.const_mul M).mul_const _)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => bndB n s hs t ht))
      _ = KB * eN A α n := by rw [integral_mul_const, integral_const_mul]
      _ ≤ (KA + KB + KI) * eN A α n := mul_le_mul_of_nonneg_right (by linarith) (hen n)
  · unfold Ij
    refine differentiableOn_integral_of_dominated_ae (μ := volume.restrict (Ioi V)) (isOpen_domD A)
      (b := fun t => Real.exp (π * 2) * bW t * eN A α n) ((hbWint.const_mul _).mul_const _)
      (fun s hs => ?_) (fun t s hs => ?_) ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t ht s hs => bndI n s hs t ht))
    · exact ((continuousOn_wline_cpow _ hV0).mul (continuous_En A α n).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · exact ((differentiable_wline_cpow A t 1 s).mul_const _).differentiableWithinAt
  · intro s hs
    unfold Ij
    calc ‖∫ t in Ioi V, wline t ^ (-(betaS A s + 1)) * En A α n t‖
        ≤ ∫ t in Ioi V, Real.exp (π * 2) * bW t * eN A α n :=
          norm_integral_le_of_norm_le ((hbWint.const_mul _).mul_const _)
            ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => bndI n s hs t ht))
      _ = KI * eN A α n := by rw [integral_mul_const, integral_const_mul]
      _ ≤ (KA + KB + KI) * eN A α n := mul_le_mul_of_nonneg_right (by linarith) (hen n)

end Selberg.GapTwo.Std

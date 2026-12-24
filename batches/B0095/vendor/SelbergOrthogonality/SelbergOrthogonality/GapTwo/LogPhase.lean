module

public import SelbergOrthogonality.GapTwo.Jterm
public import SelbergOrthogonality.GapTwo.LogContour

@[expose] public section

noncomputable section
open Real Complex MeasureTheory Set Filter Topology

namespace Selberg.GapTwo

def Psi (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (η : ℂ) : ℂ :=
  cexp (η / d) - ∑ e ∈ S, (b e : ℂ) * cexp (e * η)

def F1 (d κ : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (Y X Λ : ℝ) (w η : ℂ) : ℂ :=
  cexp (-((Y / X : ℝ) : ℂ) * cexp (κ * η) + I * Λ * Psi d S b η + w * η)

def F2 (d Λ : ℝ) (w η : ℂ) : ℂ := cexp (I * Λ * cexp (η / d) + w * η)

theorem Psi_differentiable (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) : Differentiable ℂ (Psi d S b) := by
  unfold Psi
  fun_prop

theorem F1_differentiable (d κ : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (Y X Λ : ℝ) (w : ℂ) :
    Differentiable ℂ (F1 d κ S b Y X Λ w) := by
  unfold F1
  have := Psi_differentiable d S b
  fun_prop

theorem F2_differentiable (d Λ : ℝ) (w : ℂ) : Differentiable ℂ (F2 d Λ w) := by
  unfold F2
  fun_prop

theorem cexp_line_re (c u θ : ℝ) : (cexp (c * ((u : ℂ) + θ * I))).re = Real.exp (c * u) * Real.cos (c * θ) := by
  rw [show (c : ℂ) * ((u : ℂ) + θ * I) = ((c * u : ℝ) : ℂ) + ((c * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_re]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]

theorem cexp_line_im (c u θ : ℝ) : (cexp (c * ((u : ℂ) + θ * I))).im = Real.exp (c * u) * Real.sin (c * θ) := by
  rw [show (c : ℂ) * ((u : ℂ) + θ * I) = ((c * u : ℝ) : ℂ) + ((c * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_im]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    mul_one, zero_add]

theorem div_line (d u θ : ℝ) : ((u : ℂ) + θ * I) / d = ((1 / d : ℝ) : ℂ) * ((u : ℂ) + θ * I) := by
  push_cast
  ring

theorem Psi_im (d : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (u θ : ℝ) :
    (Psi d S b ((u : ℂ) + θ * I)).im = Real.exp (1 / d * u) * Real.sin (1 / d * θ) -
      ∑ e ∈ S, b e * (Real.exp (e * u) * Real.sin (e * θ)) := by
  unfold Psi
  rw [Complex.sub_im, div_line, cexp_line_im, Complex.im_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Complex.mul_im, cexp_line_im]
  simp

theorem norm_F1 (d κ : ℝ) (S : Finset ℝ) (b : ℝ → ℝ) (Y X Λ : ℝ) (w : ℂ) (u θ : ℝ) :
    ‖F1 d κ S b Y X Λ w ((u : ℂ) + θ * I)‖ =
      Real.exp (-(Y / X) * (Real.exp (κ * u) * Real.cos (κ * θ)) -
        Λ * (Psi d S b ((u : ℂ) + θ * I)).im + (w.re * u - w.im * θ)) := by
  unfold F1
  rw [Complex.norm_exp]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, cexp_line_re, Complex.mul_im, Complex.add_im,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  ring

theorem norm_F2 (d Λ : ℝ) (w : ℂ) (u θ : ℝ) :
    ‖F2 d Λ w ((u : ℂ) + θ * I)‖ =
      Real.exp (-(Λ * (Real.exp (1 / d * u) * Real.sin (1 / d * θ))) + (w.re * u - w.im * θ)) := by
  unfold F2
  rw [Complex.norm_exp, div_line]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, cexp_line_im, Complex.mul_im, cexp_line_re, Complex.add_im,
    mul_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  ring

theorem cpow_cexp_of_im {ζ : ℂ} (hζ : |ζ.im| < π) (c : ℂ) : (cexp ζ) ^ c = cexp (c * ζ) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp, mul_comm]
  · linarith [abs_lt.mp hζ]
  · linarith [abs_lt.mp hζ]

theorem hK_scaled (f : Phase) (X : ℝ) {d : ℝ} (_hd : d ≠ 0) (L : ℝ) {Kr : ℝ} (hKr : Kr ≠ 0)
    (w : ℂ) {η : ℂ} (hη : |η.im| < π) :
    hK f X (-(I * Kr)) d (cexp (L + η)) * cexp (w * (L + η)) =
      cexp (w * L) * (F1 d f.lexp f.support
        (fun e => 2 * π * f e * Real.exp (e * L) / (Kr * Real.exp (1 / d * L)))
        (Real.exp (f.lexp * L)) X (Kr * Real.exp (1 / d * L)) w η -
        F2 d (Kr * Real.exp (1 / d * L)) w η) := by
  have hζ : |((L : ℂ) + η).im| < π := by simpa using hη
  have hsc (c : ℝ) : cexp ((c : ℂ) * ((L : ℂ) + η)) = (Real.exp (c * L) : ℂ) * cexp (c * η) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    ring_nf
  have hΛ : Kr * Real.exp (1 / d * L) ≠ 0 := mul_ne_zero hKr (Real.exp_pos _).ne'
  unfold hK EC uX fC F1 F2 Psi Finsupp.sum
  simp only [cpow_cexp_of_im hζ]
  rw [hsc, hsc]
  have hsum : ∑ e ∈ f.support, (f e : ℂ) * cexp ((e : ℂ) * ((L : ℂ) + η)) =
      ((Kr * Real.exp (1 / d * L) : ℝ) : ℂ) / (2 * π) *
        ∑ e ∈ f.support, ((2 * π * f e * Real.exp (e * L) / (Kr * Real.exp (1 / d * L)) : ℝ) : ℂ) *
          cexp (e * η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hsc]
    have hΛ' : ((Kr * Real.exp (1 / d * L) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hΛ
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hKr' : (Kr : ℂ) ≠ 0 := by exact_mod_cast hKr
    push_cast
    field_simp
  rw [hsum]
  have hdiv : ((1 / d : ℝ) : ℂ) * η = η / d := by push_cast; ring
  rw [hdiv]
  rw [sub_mul, one_mul, ← Complex.exp_add, sub_mul, ← Complex.exp_add, ← Complex.exp_add, mul_sub,
    ← Complex.exp_add, ← Complex.exp_add]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  congr 2
  · push_cast
    field_simp
    ring
  · push_cast
    ring

end Selberg.GapTwo

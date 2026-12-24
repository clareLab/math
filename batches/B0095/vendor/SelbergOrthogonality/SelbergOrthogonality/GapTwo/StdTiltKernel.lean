module

public import SelbergOrthogonality.GapTwo.StdTilt
public import SelbergOrthogonality.GapTwo.StdGap

@[expose] public section

noncomputable section

open Real Complex Set Filter MeasureTheory Finset
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo.Std

def realTau (A : Archimedean) (α : ℝ) (n : ℕ) : ℝ := rho A α n / A.degree

def tilt (τ : ℝ) : ℝ := if 0 < τ then -1/4 else 1/4

theorem abs_tilt (τ : ℝ) : |tilt τ| = 1/4 := by unfold tilt; split_ifs <;> norm_num

theorem tilt_mul (τ : ℝ) : tilt τ * τ = -|τ| /4 := by
  unfold tilt
  split_ifs with h
  · rw [abs_of_pos h]; ring
  · rw [abs_of_nonpos (le_of_not_gt h)]; ring

def psiW (A : Archimedean) (α : ℝ) (Δ : ℂ) (n : ℕ) (s w : ℂ) : ℂ :=
  PhiK A α s w * Complex.exp (w * ((realTau A α n : ℂ) - Δ))

theorem psiW_eq (A : Archimedean) (α : ℝ) (Δ : ℂ) (n : ℕ) (s : ℂ) (t : ℝ) :
    psiW A α Δ n s (wline t) = Psi A α Δ n s t := by
  unfold psiW Psi realTau
  rw [show wline t * (((rho A α n / A.degree : ℝ):ℂ)-Δ) = -(wline t*Δ) + wline t/A.degree*rho A α n by push_cast; ring,
    Complex.exp_add]
  ring

theorem psiW_norm (A : Archimedean) (α : ℝ) (Δ : ℂ) (n : ℕ) (s w : ℂ) :
    ‖psiW A α Δ n s w‖ = ‖PhiK A α s w‖ * Real.exp (w.re * (realTau A α n - Δ.re) + w.im * Δ.im) := by
  unfold psiW
  rw [norm_mul,Complex.norm_exp]
  simp

theorem up_exp_bound {V t τ ε r : ℝ} {Δ : ℂ} (hε : 0 < ε) (_hr : 0 < r) (hGap : ε ≤ |τ|)
    (hsmall : r ≤ ε/16) (hΔ : ‖Δ‖ ≤ r) (hV : 9 ≤ V) (ht : V ≤ t) :
      (upLine V (tilt τ) t).re * (τ - Δ.re) + t * Δ.im ≤ cLine * τ + |cLine| *r+r*V-(ε/8)*(t-V) := by
  have hDre := (abs_re_le_norm Δ).trans hΔ
  have hDim := (abs_im_le_norm Δ).trans hΔ
  have hA : tilt τ * (τ - Δ.re) ≤ -ε/4 + r/4 := by
    have h1 : -(tilt τ * Δ.re) ≤ r/4 := by
      calc _ ≤ |tilt τ * Δ.re| := neg_le_abs _
        _ = |Δ.re| / 4 := by rw [abs_mul,abs_tilt]; ring
        _ ≤ r/4 := by linarith
    linarith [tilt_mul τ]
  have hC : -(cLine * Δ.re) ≤ |cLine| * r := by
    calc _ ≤ |cLine * Δ.re| := neg_le_abs _
      _ = |cLine| *|Δ.re| := abs_mul _ _
      _ ≤ |cLine| *r := mul_le_mul_of_nonneg_left hDre (abs_nonneg _)
  rw [upLine_re]
  have h1 := mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr ht)
  have h2 := mul_le_mul_of_nonneg_left (le_trans (le_abs_self Δ.im) hDim) (show 0 ≤ t by linarith)
  have h3 := mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr ht)
  nlinarith

theorem up_exp_bound_hor {V t τ ε r u : ℝ} {Δ : ℂ} (_hε : 0 < ε) (hr : 0 < r) (hGap : ε ≤ |τ|)
    (hsmall : r ≤ ε/16) (hΔ : ‖Δ‖ ≤ r) (_hV : 9 ≤ V) (ht : V ≤ t) (hu : u ∈ Icc (0:ℝ) 1) :
    (upLine V (u*tilt τ) t).re * (τ-Δ.re) + t*Δ.im ≤ cLine*τ+|cLine| *r+t*Δ.im := by
  have hDre := (abs_re_le_norm Δ).trans hΔ
  have hA : tilt τ*(τ-Δ.re) ≤ 0 := by
    have h1 : -(tilt τ*Δ.re) ≤ r/4 := by
      calc _ ≤ |tilt τ*Δ.re| := neg_le_abs _
        _ = |Δ.re| /4 := by rw [abs_mul,abs_tilt]; ring
        _ ≤ r/4 := by linarith
    linarith [tilt_mul τ]
  have hC : -(cLine*Δ.re) ≤ |cLine| *r := by
    calc _ ≤ |cLine*Δ.re| := neg_le_abs _
      _ = |cLine| *|Δ.re| := abs_mul _ _
      _ ≤ |cLine| *r := mul_le_mul_of_nonneg_left hDre (abs_nonneg _)
  rw [upLine_re]
  have h2 := mul_nonpos_of_nonneg_of_nonpos hu.1 hA
  have h3 := mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.mpr ht)
  nlinarith

theorem phi_diff_at_s_of_im (A : Archimedean) (hd : 0 < A.degree) (S α : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ s w : ℂ, ‖s‖ ≤ S → L < w.im → DifferentiableAt ℂ (fun s => PhiK A α s w) s ∧
      DifferentiableAt ℂ (fun w => PhiK A α s w) w := by
  let B : Fin A.r → ℝ := fun j => |(A.shift j).im| / A.weight j
  have hB0 : ∀ j, 0 ≤ B j := fun j => div_nonneg (abs_nonneg _) (A.hw j).le
  set L := A.degree * (max S 0 + ∑ j, B j + 1) with hL
  have hL0 : 0 ≤ L := mul_nonneg hd.le (by linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => hB0 j),le_max_right S 0])
  refine ⟨L,hL0,fun s w hs hw => ?_⟩
  have hsum : ∀ j, B j ≤ ∑ k, B k := fun j => Finset.single_le_sum (fun k _ => hB0 k) (mem_univ j)
  have hwi : max S 0 + ∑ j, B j + 1 < w.im/A.degree := by
    rw [lt_div_iff₀ hd]
    linarith
  have hpole : ∀ j : Fin A.r, ∀ m : ℕ, (A.weight j : ℂ)*(1-(s+w/A.degree))+conj (A.shift j) ≠ -(m:ℂ) := by
    intro j m he
    have him := congrArg Complex.im he
    simp at him
    have hsim : -max S 0 ≤ s.im := by linarith [neg_abs_le s.im,Complex.abs_im_le_norm s, le_max_left S 0]
    have hj := hsum j
    have hBj : A.weight j * B j = |(A.shift j).im| := by dsimp [B]; field_simp [(A.hw j).ne']
    have hjs : 0 < A.weight j * (s.im+w.im/A.degree-B j) := mul_pos (A.hw j) (by linarith)
    have hj' : 0 < A.weight j * (s.im+w.im/A.degree) + (A.shift j).im := by
      nlinarith [neg_abs_le (A.shift j).im]
    linarith
  have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
  have hRt : DifferentiableAt ℂ (Rt A) (s+w/A.degree) := by
    unfold Rt
    refine DifferentiableAt.mul ?_ ?_
    · exact (differentiableAt_const _).sub (differentiableAt_id.const_mul _) |>.const_cpow (Or.inl hQ)
    · have := DifferentiableAt.finsetProd (u:=Finset.univ) (x:=s+w/A.degree)
          (f:=fun j v => Complex.Gamma ((A.weight j:ℂ)*(1-v)+conj (A.shift j)) *
            (Complex.Gamma ((A.weight j:ℂ)*v+A.shift j))⁻¹) (fun j _ => by
          refine DifferentiableAt.mul ?_ ?_
          · exact (Complex.differentiableAt_Gamma _ (hpole j)).comp (s+w/A.degree) (f := fun v => (A.weight j:ℂ)*(1-v)+conj (A.shift j)) (by fun_prop)
          · exact (Complex.differentiable_one_div_Gamma _).comp _ (by fun_prop))
      convert this using 1
      funext v
      simp [Finset.prod_apply]
  have hGamma : DifferentiableAt ℂ Complex.Gamma w := by
    refine Complex.differentiableAt_Gamma _ fun m he => ?_
    have := congrArg Complex.im he
    simp at this
    linarith
  constructor
  · unfold PhiK
    exact (hRt.comp s (f := fun s : ℂ => s+w/A.degree) (by fun_prop)).const_mul _
  · unfold PhiK
    refine ((hGamma.mul ?_).mul ?_).mul ?_
    · fun_prop
    · fun_prop
    · exact hRt.comp w (f := fun w : ℂ => s+w/A.degree) (by fun_prop)

end Selberg.GapTwo.Std

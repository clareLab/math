module

public import SelbergOrthogonality.ComplexStirlingShift

@[expose] public section

noncomputable section
open Real

namespace Selberg

def stirlingVerticalLog (a t : ℝ) : ℂ :=
  ((a:ℂ)-1/2)*(Real.log t:ℂ) - (π*t/2:ℝ) +
    ((t*(Real.log t-1)+π/2*(a-1/2):ℝ):ℂ)*Complex.I

private theorem log_ofReal_mul_I {t : ℝ} (ht : 0 < t) :
    Complex.log ((t:ℂ)*Complex.I) = (Real.log t:ℂ)+(π:ℂ)/2*Complex.I := by
  rw [Complex.log_ofReal_mul ht Complex.I_ne_zero, Complex.log_I]

theorem stirlingLog_vertical_error {a t B : ℝ} (ha : |a| ≤ B)
    (hB : 1 ≤ B) (ht : 2*B ≤ t) :
    ‖stirlingLog ((a:ℂ)+(t:ℂ)*Complex.I)-stirlingVerticalLog a t‖ ≤ 4*B^2/t := by
  have ht₀ : 0 < t := by linarith
  have htI : ‖(t:ℂ)*Complex.I‖ = t := by
    rw [Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg ht₀.le]
  have hR : 0 ≤ ((t:ℂ)*Complex.I).re := by simp [Complex.mul_re]
  have ht' : 2*B ≤ ‖(t:ℂ)*Complex.I‖ := by rwa [htI]
  have h := norm_stirlingLog_shift_error hR ha hB ht'
  rw [htI, log_ofReal_mul_I ht₀, add_comm ((t:ℂ)*Complex.I) (a:ℂ)] at h
  have he : stirlingVerticalLog a t = stirlingLog ((t:ℂ)*Complex.I)+
      (a:ℂ)*((Real.log t:ℂ)+(π:ℂ)/2*Complex.I) := by
    unfold stirlingVerticalLog stirlingLog
    rw [log_ofReal_mul_I ht₀]
    push_cast
    linear_combination -((π:ℂ)*(t:ℂ)/2)*Complex.I_sq
  rwa [he, sub_add_eq_sub_sub]

theorem complexStirling_vertical : ∃ C : ℝ, 0 < C ∧ ∀ a t B : ℝ,
    -1 < a → |a|+1 ≤ B → 2*B ≤ t →
    ∃ E : ℂ, ‖E‖ ≤ (4*B^2+2*B+8)/t ∧
      Complex.Gamma ((a:ℂ)+(t:ℂ)*Complex.I) = (C:ℂ)*Complex.exp (stirlingVerticalLog a t + E) := by
  obtain ⟨C,hC,hG⟩ := complexStirling
  refine ⟨C,hC,fun a t B ha hB ht => ?_⟩
  have hb : 1 ≤ B := by linarith [abs_nonneg a]
  have ht₀ : 0 < t := by linarith
  let z := (a:ℂ)+(t:ℂ)*Complex.I
  let w := (a:ℂ)/((t:ℂ)*Complex.I)
  let z₁ := ((a+1:ℝ):ℂ)+(t:ℂ)*Complex.I
  have hz : z.im = t := by simp [z, Complex.mul_im]
  have hz₀ : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at hz; exact ht₀.ne hz
  have hz₁ : z₁ = z+1 := by unfold z₁ z; push_cast; ring
  have hpos : 0 < z₁.re := by simp [z₁, Complex.mul_re]; linarith
  have ha₁ : |a+1| ≤ B := (abs_add_le a 1).trans (by simpa using hB)
  have h₁ := stirlingLog_vertical_error ha₁ hb ht
  change ‖stirlingLog z₁-stirlingVerticalLog (a+1) t‖ ≤ _ at h₁
  have h_im : z₁.im = t := by rw [hz₁, Complex.add_im, hz, Complex.one_im, add_zero]
  have h₂ : ‖stirlingRemainder z₁‖ ≤ 8/t := by
    refine (stirlingRemainder_bound_im hpos (by rw [h_im, abs_of_pos ht₀]; linarith)).trans ?_
    rw [h_im, abs_of_pos ht₀, div_le_div_iff₀ (by linarith) ht₀]
    linarith
  have hW : ‖w‖ ≤ B/t := by
    unfold w
    rw [Complex.norm_div, Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg ht₀.le,
      Complex.norm_real, Real.norm_eq_abs]
    gcongr
    linarith
  have hW1 : ‖w‖ ≤ 1/2 := hW.trans ((div_le_iff₀ ht₀).mpr (by linarith))
  have hW2 : 0 < (1+w).re := by
    have h := abs_le.mp ((Complex.abs_re_le_norm w).trans hW1)
    rw [Complex.add_re, Complex.one_re]
    linarith [h.1]
  have hlogz : Complex.log z = (Real.log t:ℂ)+(π:ℂ)/2*Complex.I+Complex.log (1+w) := by
    have h₀ : (t:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht₀.ne') Complex.I_ne_zero
    have hRe : 0 ≤ ((t:ℂ)*Complex.I).re := by simp [Complex.mul_re]
    change Complex.log ((a:ℂ)+(t:ℂ)*Complex.I) = _
    rw [add_comm, log_add_real_div (b := a) h₀ hRe hW2, log_ofReal_mul_I ht₀]
  have hc : ‖Complex.log (1+w)‖ ≤ (2*B)/t := by
    refine (Complex.norm_log_one_add_half_le_self hW1).trans ?_
    calc
      _ ≤ (2:ℝ)*‖w‖ := by gcongr; norm_num
      _ ≤ (2:ℝ)*(B/t) := by gcongr
      _ = _ := by ring
  let E := (stirlingLog z₁-stirlingVerticalLog (a+1) t)+stirlingRemainder z₁-Complex.log (1+w)
  refine ⟨E, ?_, ?_⟩
  · unfold E
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) hc).trans_eq (by ring)
  · change Complex.Gamma z = _
    have hrec : Complex.Gamma z = Complex.Gamma z₁/z := by
      rw [hz₁, Complex.Gamma_add_one _ hz₀, mul_comm, mul_div_cancel_right₀ _ hz₀]
    rw [hrec, hG z₁ hpos, ← Complex.exp_log hz₀, mul_div_assoc, ← Complex.exp_sub, hlogz]
    congr 2
    unfold E stirlingVerticalLog
    push_cast
    ring

end Selberg

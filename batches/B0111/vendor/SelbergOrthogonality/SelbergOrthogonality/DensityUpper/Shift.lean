module

public import SelbergOrthogonality.DensityUpper.Cutoff
public import PrimeNumberTheoremAnd.ResidueCalcOnRectangles

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory Complex Asymptotics
open scoped Topology Interval
namespace Selberg

def shiftKernel (m : ℕ) (g : ℂ → ℂ) (s : ℂ) (Y : ℝ) (z : ℂ) : ℂ :=
  value m g (s + z) * (Y : ℂ) ^ z * Vt z

theorem value_differentiableAt {g : ℂ → ℂ} (hg : Differentiable ℂ g) (m : ℕ) {z : ℂ}
    (hz : z ≠ 1) : DifferentiableAt ℂ (value m g) z := by
  unfold value
  exact (hg z).div (by fun_prop) (pow_ne_zero _ (sub_ne_zero.mpr hz))

theorem shiftKernel_differentiableAt {g : ℂ → ℂ} (hg : Differentiable ℂ g) (m : ℕ) (s : ℂ)
    {Y : ℝ} (hY : 0 < Y) {z : ℂ} (hz : z ≠ 0) (hsz : s + z ≠ 1) :
    DifferentiableAt ℂ (shiftKernel m g s Y) z := by
  unfold shiftKernel Vt
  have h1 : DifferentiableAt ℂ (fun z => value m g (s + z)) z :=
    (value_differentiableAt hg m hsz).comp z (by fun_prop)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (Y : ℂ) ^ z) z :=
    (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast hY.ne'))
  exact (h1.mul h2).mul ((W_differentiable z).div differentiableAt_id hz)

theorem Continuation.rect_residue {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) {Y : ℝ} (hY : 0 < Y) {s : ℂ} {x₀ c H : ℝ} (hx₀ : x₀ < 0)
    (hc : 0 < c) (hH : 0 < H) (hsH : H < s.im) :
    RectangleIntegral' (shiftKernel m g s Y) ((x₀ : ℂ) - I * (H : ℂ)) ((c : ℂ) + I * (H : ℂ)) =
      value m g s := by
  refine ResidueTheoremOnRectangleWithSimplePole' (p := 0) ?_ ?_ ?_ ?_ ?_
  · simp; linarith
  · simp; linarith
  · rw [rectangle_mem_nhds_iff]
    simp only [mem_reProdIm, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_self, sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add,
      zero_sub, add_im, Complex.zero_re, Complex.zero_im]
    constructor
    · rw [uIoo_of_lt (by linarith)]
      exact ⟨hx₀, hc⟩
    · rw [uIoo_of_lt (by linarith)]
      exact ⟨by linarith, hH⟩
  · intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply shiftKernel_differentiableAt h.entire m s hY hz.2
    intro he
    have hzim : -H ≤ z.im := by
      have := hz.1
      rw [Rectangle] at this
      simp only [mem_reProdIm, sub_im, ofReal_im, mul_im, I_re, zero_mul, I_im, ofReal_re,
        one_mul, zero_add, zero_sub, add_im] at this
      have h2 := this.2
      rw [uIcc_of_le (by linarith : -H ≤ H)] at h2
      exact h2.1
    have := congrArg Complex.im he
    simp only [add_im, one_im] at this
    linarith
  · set k : ℂ → ℂ := fun z => value m g (s + z) * (Y : ℂ) ^ z * Wb z with hk
    have hk0 : k 0 = value m g s := by simp [hk, W_zero]
    have hkd : DifferentiableAt ℂ k 0 := by
      have h1 : DifferentiableAt ℂ (fun z => value m g (s + z)) 0 := by
        refine (value_differentiableAt h.entire m ?_).comp (0:ℂ) (by fun_prop)
        intro he
        have := congrArg Complex.im he
        simp only [add_zero, one_im] at this
        linarith
      have h2 : DifferentiableAt ℂ (fun z : ℂ => (Y : ℂ) ^ z) 0 :=
        (differentiableAt_id).const_cpow (Or.inl (by exact_mod_cast hY.ne'))
      exact (h1.mul h2).mul (W_differentiable 0)
    have ht := hasDerivAt_iff_tendsto_slope.mp hkd.hasDerivAt
    refine (ht.isBigO_one (F := ℂ)).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [slope_fun_def_field, hk0]
    simp only [Pi.sub_apply, shiftKernel, Vt, hk, sub_zero]
    field_simp

theorem Continuation.shift_identity {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}
    (h : Continuation a A m g) (hR : Ramanujan a) {Y : ℝ} (hY : 0 < Y) {s : ℂ} {x₀ c H : ℝ}
    (hx₀ : x₀ < 0) (hc : 0 < c) (hs : 1 < s.re + c) (hH : 0 < H) (hsH : H < s.im) :
    value m g s - LSeries (cutoff a Y) s =
      (1 / (2 * π * I)) * (HIntegral (shiftKernel m g s Y) x₀ c (-H) -
        HIntegral (shiftKernel m g s Y) x₀ c H) -
      (1 / (2 * π) : ℂ) * (∫ y in -H..H, shiftKernel m g s Y (x₀ + y * I)) -
      (1 / (2 * π) : ℂ) * ((∫ y : ℝ, shiftKernel m g s Y (c + y * I)) -
        ∫ y in -H..H, shiftKernel m g s Y (c + y * I)) := by
  have hr := h.rect_residue hY hx₀ hc hH hsH
  have hm := h.mellin_cutoff hR hY hc hs
  have e : (∫ y : ℝ, value m g (s + vline c y) * (Y : ℂ) ^ vline c y * Vt (vline c y)) =
      ∫ y : ℝ, shiftKernel m g s Y (c + y * I) := rfl
  rw [e] at hm
  rw [← hr, hm]
  unfold RectangleIntegral' RectangleIntegral VIntegral
  simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
    sub_zero, add_re, add_zero, sub_im, mul_im, one_mul, zero_add, zero_sub, add_im, smul_eq_mul]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  ring

end Selberg

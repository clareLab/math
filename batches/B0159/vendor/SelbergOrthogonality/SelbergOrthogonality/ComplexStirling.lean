module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.PSeries

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate

namespace Selberg

def stirlingLog (z : ℂ) : ℂ := (z - 1/2) * Complex.log z - z

def stirlingIncrement (z : ℂ) : ℂ := stirlingLog (z+1) - stirlingLog z - Complex.log z

def stirlingRemainder (z : ℂ) : ℂ := ∑' j : ℕ, stirlingIncrement (z+j)

private theorem log_add_inv {z : ℂ} (hz : 0 < z.re) :
    Complex.log (z+1) = Complex.log z + Complex.log (1+z⁻¹) := by
  have h₀ : z ≠ 0 := fun h => by simp [h] at hz
  have h₁ : 0 < (1+z⁻¹).re := by
    rw [Complex.add_re, Complex.one_re, Complex.inv_re]
    linarith [div_nonneg hz.le (Complex.normSq_nonneg z)]
  have h₂ : 1+z⁻¹ ≠ 0 := fun h => by simp [h] at h₁
  have ha := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hb := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h₁)
  have he : z*(1+z⁻¹) = z+1 := by field_simp
  rw [← he, Complex.log_mul h₀ h₂]
  rw [abs_lt] at ha hb
  exact ⟨by linarith [ha.1,hb.1], by linarith [ha.2,hb.2]⟩

private theorem stirlingIncrement_eq {z : ℂ} (hz : 0 < z.re) :
    stirlingIncrement z = (z+1/2)*Complex.log (1+z⁻¹)-1 := by
  unfold stirlingIncrement stirlingLog
  rw [log_add_inv hz]
  ring

private theorem log_second_order {w : ℂ} (hw : ‖w‖ ≤ 1/2) :
    ‖Complex.log (1+w)-(w-w^2/2)‖ ≤ ‖w‖^3 := by
  have hw' : ‖w‖ < 1 := hw.trans_lt (by norm_num)
  have h := Complex.norm_log_sub_logTaylor_le 2 hw'
  have hp : Complex.logTaylor 3 w = w-w^2/2 := by
    norm_num [Complex.logTaylor_succ, Complex.logTaylor_zero, Pi.add_apply]
    ring
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h
  rw [hp] at h
  refine h.trans ?_
  rw [mul_div_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3), one_mul, inv_eq_one_div, div_le_iff₀ (by linarith)]
  linarith

theorem stirlingIncrement_bound {z : ℂ} (hz : 0 < z.re) (hb : 2 ≤ ‖z‖) :
    ‖stirlingIncrement z‖ ≤ 2 / ‖z‖^2 := by
  have hp : 0 < ‖z‖ := by linarith
  have hz₀ := norm_ne_zero_iff.mp hp.ne'
  have hw : ‖z⁻¹‖ ≤ 1/2 := by
    rw [norm_inv, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  rw [stirlingIncrement_eq hz]
  have he : (z+1/2)*Complex.log (1+z⁻¹)-1 =
      (z+1/2)*(Complex.log (1+z⁻¹)-(z⁻¹-(z⁻¹)^2/2)) - (z⁻¹)^2/4 := by
    field_simp
    ring
  rw [he]
  calc
    _ ≤ ‖z+1/2‖*‖Complex.log (1+z⁻¹)-(z⁻¹-(z⁻¹)^2/2)‖ + ‖(z⁻¹)^2/4‖ := by
      rw [← Complex.norm_mul]
      exact norm_sub_le _ _
    _ ≤ (‖z‖+1/2)*‖z⁻¹‖^3 + ‖(z⁻¹)^2/4‖ := by
      have ha : ‖z+1/2‖ ≤ ‖z‖+1/2 := by
        refine (norm_add_le _ _).trans_eq ?_
        norm_num [norm_div]
      gcongr
      exact log_second_order hw
    _ ≤ _ := by
      rw [norm_div, norm_pow, norm_inv]
      norm_num only [Complex.norm_ofNat]
      field_simp
      nlinarith

private theorem stirlingRemainder_summable_norm {z : ℂ} (hz : 0 < z.re) :
    Summable fun j : ℕ => ‖stirlingIncrement (z+j)‖ := by
  rw [← summable_nat_add_iff 2]
  refine Summable.of_nonneg_of_le (g := fun j : ℕ => ‖stirlingIncrement (z+(j+2:ℕ))‖)
    (f := fun j : ℕ => 2*((j+2:ℕ):ℝ)⁻¹^2) (fun _ => norm_nonneg _) ?_ ?_
  · intro j
    have hr : (z+(j+2:ℕ)).re = z.re+((j+2:ℕ):ℝ) := by simp
    have hb : ((j+2:ℕ):ℝ) ≤ ‖z+(j+2:ℕ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [hr]
      linarith
    have hj : (2:ℝ) ≤ ((j+2:ℕ):ℝ) := by exact_mod_cast (by omega : 2 ≤ j+2)
    refine (stirlingIncrement_bound (by rw [hr]; linarith) (hj.trans hb)).trans ?_
    rw [div_eq_mul_inv, inv_pow]
    gcongr
  · have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
    have h' := (summable_nat_add_iff 2).mpr h
    simpa only [inv_pow] using h'.mul_left 2

private theorem stirlingRemainder_summable {z : ℂ} (hz : 0 < z.re) :
    Summable fun j : ℕ => stirlingIncrement (z+j) := (stirlingRemainder_summable_norm hz).of_norm

theorem stirlingRemainder_bound {z : ℂ} (hz : 0 < z.re) (hb : 2 ≤ ‖z‖) :
    ‖stirlingRemainder z‖ ≤ 4 / (‖z‖-1) := by
  let v := ‖z‖
  have hv : 2 ≤ v := hb
  have hp : 0 < v-1 := by linarith
  unfold stirlingRemainder
  refine (norm_tsum_le_tsum_norm (stirlingRemainder_summable_norm hz)).trans ?_
  apply le_of_tendsto (stirlingRemainder_summable_norm hz).hasSum.tendsto_sum_nat
  exact Eventually.of_forall fun n => by
    calc
      _ ≤ ∑ j ∈ range n, 4 * ((v+j-1)⁻¹-(v+j)⁻¹) := by
        apply sum_le_sum
        intro j _
        have h₀ : 0 ≤ (j:ℝ) := by positivity
        have h₁ : 0 < v+(j:ℝ)-1 := by linarith
        have h₂ : 0 < v+(j:ℝ) := by linarith
        have hsq₀ : v^2+(j:ℝ)^2 ≤ ‖z+j‖^2 := by
          unfold v
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.natCast_re,
            Complex.add_im, Complex.natCast_im, add_zero]
          nlinarith [mul_nonneg hz.le h₀]
        have hzj : 2 ≤ ‖z+j‖ := by nlinarith [sq_nonneg (j:ℝ), norm_nonneg (z+j:ℂ)]
        have hsq : (v+(j:ℝ))^2 ≤ 2*‖z+j‖^2 := by
          nlinarith [sq_nonneg (v-(j:ℝ))]
        refine (stirlingIncrement_bound (by simp; positivity) hzj).trans ?_
        rw [show (v+(j:ℝ)-1)⁻¹-(v+(j:ℝ))⁻¹ = 1/((v+(j:ℝ)-1)*(v+(j:ℝ))) by
          field_simp
          ring]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (mul_pos h₁ h₂)]
        nlinarith
      _ = 4 * ((v-1)⁻¹-(v+n-1)⁻¹) := by
        rw [← mul_sum]
        congr 1
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, ih, Nat.cast_succ, show v+((n:ℝ)+1)-1 = v+n by ring]
          ring
      _ ≤ 4 / (v-1) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (by linarith : 0 ≤ v+(n:ℝ)-1))) (by norm_num)

theorem stirlingRemainder_bound_im {z : ℂ} (hz : 0 < z.re) (hb : 2 ≤ |z.im|) :
    ‖stirlingRemainder z‖ ≤ 4 / (|z.im|-1) :=
  (stirlingRemainder_bound hz (hb.trans (Complex.abs_im_le_norm z))).trans
    (div_le_div_of_nonneg_left (by norm_num) (by linarith)
      (sub_le_sub_right (Complex.abs_im_le_norm z) 1))

private theorem stirlingLog_shift_limit (z : ℂ) :
    Tendsto (fun x : ℝ => stirlingLog ((x:ℂ)+z)-stirlingLog x-z*(Real.log x:ℂ)) atTop (𝓝 0) := by
  let U (x : ℝ) := z/(x:ℂ)
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U, div_eq_mul_inv, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).ofReal.const_mul z
  have hL : Tendsto (fun x : ℝ => Complex.log (1+U x)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => 1+U x) atTop (𝓝 1) := by simpa only [add_zero] using hU.const_add 1
    have h' := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h
    rw [Complex.log_one] at h'
    exact h'.congr (fun _ => rfl)
  have hM : Tendsto (fun x : ℝ => (x:ℂ)*Complex.log (1+U x)) atTop (𝓝 z) := by
    apply Complex.tendsto_mul_log_one_add_of_tendsto
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp [U]
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  have h := (hM.add (hL.const_mul (z-1/2))).sub_const z
  rw [mul_zero, add_zero, sub_self] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (max (0:ℝ) (-z.re))] with x hx
  have hx₀ : 0 < x := (le_max_left _ _).trans_lt hx
  have hxz : (x:ℂ)+z ≠ 0 := fun he => by
    have hr := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith [(le_max_right 0 (-z.re)).trans_lt hx]
  have h₁ : 1+U x ≠ 0 := by
    intro he
    apply hxz
    dsimp [U] at he
    field_simp [Complex.ofReal_ne_zero.mpr hx₀.ne'] at he
    simpa only [add_comm, mul_zero] using he
  have hlog : Complex.log ((x:ℂ)+z) = (Real.log x:ℂ)+Complex.log (1+U x) := by
    have he : (x:ℂ)*(1+U x)=(x:ℂ)+z := by
      dsimp [U]
      field_simp [Complex.ofReal_ne_zero.mpr hx₀.ne']
    rw [← he, Complex.log_ofReal_mul hx₀ h₁]
  unfold stirlingLog
  rw [hlog, Complex.ofReal_log hx₀.le]
  ring

private theorem stirling_log_sum (z : ℂ) (n : ℕ) :
    (∑ j ∈ range n, Complex.log (z+j)) =
      stirlingLog (z+n) - stirlingLog z - ∑ j ∈ range n, stirlingIncrement (z+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ, ← add_assoc]
    unfold stirlingIncrement
    ring

private theorem stirling_prod_log {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    (∏ j ∈ range n, (z+j)) = Complex.exp (∑ j ∈ range n, Complex.log (z+j)) := by
  rw [Complex.exp_sum]
  apply prod_congr rfl
  intro j _
  rw [Complex.exp_log]
  intro he
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem stirling_shift_difference_limit (z : ℂ) :
    Tendsto (fun n : ℕ => (z-1)*(Real.log n:ℂ)-stirlingLog (z+(n+1:ℕ))+stirlingLog (1+(n+1:ℕ)))
      atTop (𝓝 0) := by
  have h₁ := (stirlingLog_shift_limit (z+1)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₂ := (stirlingLog_shift_limit 2).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := h₂.sub h₁
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  ring_nf

theorem complexStirling : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.re →
    Complex.Gamma z = (C:ℂ)*Complex.exp (stirlingLog z + stirlingRemainder z) := by
  let S := stirlingLog 1+stirlingRemainder 1
  have hreal : conj S = S := by
    have hi (j : ℕ) : conj (stirlingIncrement (1+j)) = stirlingIncrement (1+j) := by
      obtain ⟨r, hr⟩ : ∃ r : ℝ, stirlingIncrement (1+j)=(r:ℂ) := by
        refine ⟨(((1+(j:ℝ)+1)-1/2)*Real.log (1+j+1)-(1+j+1))-
          (((1+(j:ℝ))-1/2)*Real.log (1+j)-(1+j))-Real.log (1+j), ?_⟩
        push_cast
        unfold stirlingIncrement stirlingLog
        rw [Complex.ofReal_log (by positivity : 0 ≤ 1+(j:ℝ)+1), Complex.ofReal_log (by positivity : 0 ≤ 1+(j:ℝ))]
        push_cast
        norm_num
      rw [hr, Complex.conj_ofReal]
    unfold S stirlingRemainder
    rw [map_add, Complex.conj_tsum, tsum_congr hi]
    norm_num [stirlingLog]
  refine ⟨Real.exp (-S.re), Real.exp_pos _, fun z hz => ?_⟩
  have hs₁ : 0 < (1:ℂ).re := by norm_num
  have hsum₁ := (stirlingRemainder_summable hz).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hsum₂ := (stirlingRemainder_summable hs₁).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim := (((stirling_shift_difference_limit z).add_const (stirlingLog z-stirlingLog 1)).add hsum₁).sub hsum₂
  rw [zero_add] at hlim
  have hG : Tendsto (fun n : ℕ => Complex.GammaSeq z n / Complex.GammaSeq 1 n) atTop (𝓝 (Complex.Gamma z)) := by
    have h := (Complex.GammaSeq_tendsto_Gamma z).div (Complex.GammaSeq_tendsto_Gamma 1) (by simp)
    change Tendsto (fun n : ℕ => Complex.GammaSeq z n / Complex.GammaSeq 1 n) _ _ at h
    simpa only [Complex.Gamma_one, div_one] using h
  apply tendsto_nhds_unique hG
  · have hw := (Complex.continuous_exp.tendsto _).comp hlim
    have hL : Complex.exp (stirlingLog z-stirlingLog 1+stirlingRemainder z-stirlingRemainder 1) =
        (Real.exp (-S.re):ℂ)*Complex.exp (stirlingLog z+stirlingRemainder z) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, show (S.re:ℂ) = S from Complex.conj_eq_iff_re.mp hreal,
        ← Complex.exp_add]
      congr 1
      unfold S
      ring
    change Tendsto _ _ (𝓝 (Complex.exp (stirlingLog z-stirlingLog 1+stirlingRemainder z-stirlingRemainder 1))) at hw
    rw [hL] at hw
    apply hw.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn₀ : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hfac : (n.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    unfold Complex.GammaSeq
    rw [stirling_prod_log hz, stirling_prod_log hs₁]
    rw [div_div_div_comm, mul_div_mul_right _ _ hfac]
    rw [Complex.cpow_def_of_ne_zero hn₀, Complex.cpow_def_of_ne_zero hn₀, ← Complex.exp_sub, ← Complex.exp_sub]
    unfold Function.comp
    rw [stirling_log_sum, stirling_log_sum, ← Complex.exp_sub]
    congr 1
    dsimp only []
    rw [Complex.natCast_log]
    ring

end Selberg

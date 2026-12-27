module

public import SelbergOrthogonality.GapTwo.StdStirling
public import SelbergOrthogonality.GapTwo.Defs

@[expose] public section

noncomputable section
open Real Finset Filter
open scoped Topology ComplexConjugate

namespace Selberg.GapTwo

open Selberg Selberg.GapTwo.Std

theorem norm_log_one_add_sub_cubic {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3)‖ ≤ ‖u‖ ^ 4 / 3 := by
  have hu' : ‖u‖ < 1 := by linarith
  have h := Complex.norm_log_sub_logTaylor_le 3 hu'
  have hp : Complex.logTaylor (3 + 1) u = u - u ^ 2 / 2 + u ^ 3 / 3 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [hp] at h
  refine h.trans ?_
  have h1 : (1 - ‖u‖)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 ≤ ‖u‖ ^ (3 + 1) := by positivity
  calc ‖u‖ ^ (3 + 1) * (1 - ‖u‖)⁻¹ / ((3 : ℕ) + 1 : ℝ) ≤ ‖u‖ ^ (3 + 1) * (4 / 3) / 4 := by
        gcongr
        norm_num
    _ = ‖u‖ ^ 4 / 3 := by ring

theorem norm_log_one_add_sub_quad {u : ℂ} (hu : ‖u‖ ≤ 1 / 4) :
    ‖Complex.log (1 + u) - (u - u ^ 2 / 2)‖ ≤ 4 / 9 * ‖u‖ ^ 3 := by
  have hu' : ‖u‖ < 1 := by linarith
  have h := Complex.norm_log_sub_logTaylor_le 2 hu'
  have hp : Complex.logTaylor (2 + 1) u = u - u ^ 2 / 2 := by
    simp [Complex.logTaylor, Finset.sum_range_succ]
    ring
  rw [hp] at h
  refine h.trans ?_
  have h1 : (1 - ‖u‖)⁻¹ ≤ 4 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have h0 : 0 ≤ ‖u‖ ^ (2 + 1) := by positivity
  calc ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / ((2 : ℕ) + 1 : ℝ) ≤ ‖u‖ ^ (2 + 1) * (4 / 3) / 3 := by
        gcongr
        norm_num
    _ = 4 / 9 * ‖u‖ ^ 3 := by ring

theorem inc_second {w : ℂ} (hw : w ≠ 0) (harg : |w.arg| ≤ 3 * π / 4) (hb : 4 ≤ ‖w‖) :
    ‖stirlingIncrement w - 1 / (12 * w ^ 2)‖ ≤ 1 / ‖w‖ ^ 3 := by
  have hp : 0 < ‖w‖ := by linarith
  set u := w⁻¹ with hu_def
  have hun : ‖u‖ = ‖w‖⁻¹ := by rw [hu_def, norm_inv]
  have hu : ‖u‖ ≤ 1 / 4 := by
    rw [hun, inv_le_comm₀ hp (by norm_num)]; linarith
  have hlog : Complex.log (w + 1) = Complex.log w + Complex.log (1 + u) := by
    have e : w + 1 = w * (1 + u) := by rw [hu_def]; field_simp
    rw [e]
    exact log_mul_one_add hw harg hu
  set r := Complex.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3) with hr
  have hrb : ‖r‖ ≤ ‖u‖ ^ 4 / 3 := norm_log_one_add_sub_cubic hu
  have hid : stirlingIncrement w - 1 / (12 * w ^ 2) = u ^ 3 / 6 + (w + 1 / 2) * r := by
    unfold stirlingIncrement stirlingLog
    rw [hlog]
    have hL : Complex.log (1 + u) = u - u ^ 2 / 2 + u ^ 3 / 3 + r := by rw [hr]; ring
    rw [hL, hu_def]
    field_simp
    ring
  rw [hid]
  have hwn : ‖w + 1 / 2‖ ≤ ‖w‖ + 1 / 2 := by
    refine (norm_add_le _ _).trans ?_; norm_num
  calc ‖u ^ 3 / 6 + (w + 1 / 2) * r‖ ≤ ‖u‖ ^ 3 / 6 + (‖w‖ + 1 / 2) * (‖u‖ ^ 4 / 3) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_pow, norm_mul]
        gcongr
        norm_num
    _ ≤ 1 / ‖w‖ ^ 3 := by
        rw [hun]
        have h4 : (1 : ℝ) / 4 * ‖w‖ ≥ 1 := by linarith
        field_simp
        nlinarith
theorem norm_add_nat_sq {w : ℂ} (hw : 0 ≤ w.re) (j : ℕ) :
    ‖w‖ ^ 2 + (j : ℝ) ^ 2 ≤ ‖w + j‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.natCast_re,
    Complex.add_im, Complex.natCast_im, add_zero]
  nlinarith [mul_nonneg hw (Nat.cast_nonneg (α := ℝ) j)]

theorem norm_le_norm_add_one {z : ℂ} (hz : 0 ≤ z.re) : ‖z‖ ≤ ‖z + 1‖ := by
  have h : ‖z‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
      Complex.add_im, Complex.one_im, add_zero]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem telescope_real {v : ℝ} (hv : 1 < v) :
    HasSum (fun j : ℕ => (v + j - 1)⁻¹ - (v + j)⁻¹) (v - 1)⁻¹ := by
  have hpos : ∀ j : ℕ, 0 ≤ (v + j - 1)⁻¹ - (v + j)⁻¹ := by
    intro j
    have h1 : 0 < v + (j : ℝ) - 1 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    exact sub_nonneg.2 (inv_anti₀ h1 (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  have hs : ∀ n : ℕ, ∑ j ∈ range n, ((v + j - 1)⁻¹ - (v + j)⁻¹) = (v - 1)⁻¹ - (v + n - 1)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      ring
  simp_rw [hs]
  have : Tendsto (fun n : ℕ => (v + n - 1)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    refine tendsto_atTop_add_const_right _ _ ?_
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (v - 1)⁻¹)).sub this

theorem rem_second {w : ℂ} (hw : 0 < w.re) (hb : 4 ≤ ‖w‖) :
    ‖stirlingRemainder w - 1 / (12 * w)‖ ≤ 12 / ‖w‖ ^ 2 := by
  set v := ‖w‖ with hv
  have hv1 : 1 < v := by linarith
  have hre : ∀ j : ℕ, 0 < (w + j).re := fun j => by simp; positivity
  have hsq : ∀ j : ℕ, v ^ 2 + (j : ℝ) ^ 2 ≤ ‖w + j‖ ^ 2 := fun j => norm_add_nat_sq hw.le j
  have hwj' : ∀ j : ℕ, v ≤ ‖w + j‖ := fun j =>
    (sq_le_sq₀ (by linarith) (norm_nonneg _)).1 (by nlinarith [hsq j, sq_nonneg (j : ℝ)])
  have hwj : ∀ j : ℕ, (v + j) ^ 2 ≤ 2 * ‖w + j‖ ^ 2 := fun j => by
    nlinarith [hsq j, sq_nonneg (v - j)]
  have hwj1 : ∀ j : ℕ, ‖w + j‖ ≤ ‖w + j + 1‖ := fun j => norm_le_norm_add_one (hre j).le
  have hpos : ∀ j : ℕ, 0 < ‖w + j‖ := fun j => by linarith [hwj' j]
  have hpos1 : ∀ j : ℕ, 0 < ‖w + j + 1‖ := fun j => by linarith [hwj1 j, hpos j]
  have hne : ∀ j : ℕ, w + j ≠ 0 := fun j => norm_pos_iff.1 (hpos j)
  have hne1 : ∀ j : ℕ, w + j + 1 ≠ 0 := fun j => norm_pos_iff.1 (hpos1 j)
  set T : ℕ → ℂ := fun j => 1 / (12 * (w + j)) - 1 / (12 * (w + j + 1)) with hT
  set g : ℕ → ℝ := fun j => (v + j - 1)⁻¹ - (v + j)⁻¹ with hg
  have hg_sum := telescope_real hv1
  have hgj : ∀ j : ℕ, g j = 1 / ((v + j - 1) * (v + j)) := fun j => by
    have h1 : v + (j : ℝ) - 1 ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    have h2 : v + (j : ℝ) ≠ 0 := by have := Nat.cast_nonneg (α := ℝ) j; linarith
    rw [hg]; field_simp; ring
  have hcube : ∀ j : ℕ, 1 / ‖w + j‖ ^ 3 ≤ 3 / v * g j := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : 0 < v + j - 1 := by linarith
    have hn := hpos j
    have h6 : ((v + j) ^ 3) ^ 2 ≤ (3 * ‖w + j‖ ^ 3) ^ 2 := by
      have e1 : ((v + j) ^ 3) ^ 2 = ((v + j) ^ 2) ^ 3 := by ring
      have e2 : (3 * ‖w + j‖ ^ 3) ^ 2 = 9 * (‖w + j‖ ^ 2) ^ 3 := by ring
      rw [e1, e2]
      have := pow_le_pow_left₀ (by positivity) (hwj j) 3
      nlinarith [pow_pos (pow_pos hn 2) 3]
    have hc : (v + j) ^ 3 ≤ 3 * ‖w + j‖ ^ 3 :=
      (sq_le_sq₀ (by positivity) (by positivity)).1 h6
    calc 1 / ‖w + j‖ ^ 3 ≤ 3 / (v + j) ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      _ ≤ 3 / (v * ((v + j - 1) * (v + j))) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          have : v * (v + j - 1) ≤ (v + j) ^ 2 := by nlinarith
          nlinarith
      _ = 3 / v * g j := by rw [hgj j]; field_simp
  have hTb : ∀ j : ℕ, ‖T j‖ ≤ 1 / 6 * g j := by
    intro j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h1 : 0 < v + j - 1 := by linarith
    have hTj : T j = 1 / (12 * ((w + j) * (w + j + 1))) := by
      rw [hT]; field_simp [hne j, hne1 j]; ring
    rw [hTj, hgj j, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat]
    have key : (v + j - 1) * (v + j) ≤ 2 * (‖w + j‖ * ‖w + j + 1‖) := by
      have a1 : (v + j - 1) * (v + j) ≤ (v + j) ^ 2 := by nlinarith
      have a2 : ‖w + j‖ ^ 2 ≤ ‖w + j‖ * ‖w + j + 1‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (hwj1 j) (hpos j).le
      linarith [hwj j]
    rw [show (1 : ℝ) / 6 * (1 / ((v + j - 1) * (v + j))) = 1 / (6 * ((v + j - 1) * (v + j))) by
      field_simp]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hTsum : HasSum T (1 / (12 * w)) := by
    have hsumm : Summable T :=
      Summable.of_norm_bounded ((hg_sum.summable.mul_left (1 / 6))) hTb
    have hlim : Tendsto (fun n => ∑ j ∈ range n, T j) atTop (𝓝 (1 / (12 * w))) := by
      have hs : ∀ n : ℕ, ∑ j ∈ range n, T j = 1 / (12 * w) - 1 / (12 * (w + n)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [sum_range_succ, ih, hT, Nat.cast_succ]
          simp only
          rw [← add_assoc]
          ring
      simp_rw [hs]
      have h0 : Tendsto (fun n : ℕ => 1 / (12 * (w + n))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          ((tendsto_const_nhds (x := (1 : ℝ) / 6)).div_atTop
            (tendsto_atTop_add_const_left _ v tendsto_natCast_atTop_atTop))
        rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
        have h1 : v + (n : ℝ) ≤ 2 * ‖w + n‖ := by nlinarith [hwj n, hpos n]
        rw [div_le_div_iff₀ (by have := hpos n; positivity) (by have := Nat.cast_nonneg (α := ℝ) n; linarith)]
        nlinarith
      simpa using (tendsto_const_nhds (x := 1 / (12 * w))).sub h0
    exact (hsumm.hasSum_iff_tendsto_nat).2 hlim
  set a : ℕ → ℂ := fun j => stirlingIncrement (w + j) - T j with ha
  have hab : ∀ j : ℕ, ‖a j‖ ≤ 6 / v * g j := by
    intro j
    have hn : 4 ≤ ‖w + j‖ := hb.trans (hwj' j)
    have harg : |(w + j).arg| ≤ 3 * π / 4 := by
      have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre j))
      linarith [Real.pi_pos]
    have hi := inc_second (hne j) harg hn
    have hp := hpos j
    have hd : 1 / (12 * (w + j) ^ 2) - T j = 1 / (12 * (w + j) ^ 2 * (w + j + 1)) := by
      rw [hT]; field_simp [hne j, hne1 j]; ring
    have hdb : ‖1 / (12 * (w + j) ^ 2 * (w + j + 1))‖ ≤ 1 / ‖w + j‖ ^ 3 := by
      rw [norm_div, norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
      rw [div_le_div_iff₀ (by have := hpos1 j; positivity) (by positivity)]
      nlinarith [hwj1 j, pow_pos hp 2]
    calc ‖a j‖ = ‖(stirlingIncrement (w + j) - 1 / (12 * (w + j) ^ 2)) +
          (1 / (12 * (w + j) ^ 2) - T j)‖ := by rw [ha]; ring_nf
      _ ≤ 1 / ‖w + j‖ ^ 3 + 1 / ‖w + j‖ ^ 3 := by
          refine (norm_add_le _ _).trans (add_le_add hi ?_)
          rw [hd]; exact hdb
      _ ≤ 6 / v * g j := by
          have e : 6 / v * g j = 2 * (3 / v * g j) := by ring
          linarith [hcube j]
  have hasum : Summable a := Summable.of_norm_bounded (hg_sum.summable.mul_left (6 / v)) hab
  have hinc : HasSum (fun j : ℕ => stirlingIncrement (w + j)) (∑' j, a j + 1 / (12 * w)) := by
    have := hasum.hasSum.add hTsum
    refine this.congr_fun fun j => ?_
    rw [ha]; ring
  have hR : stirlingRemainder w = ∑' j, a j + 1 / (12 * w) := by
    unfold stirlingRemainder
    exact hinc.tsum_eq
  rw [hR, add_sub_cancel_right]
  have hb2 := (hasum.hasSum).norm_le_of_bounded (hg_sum.mul_left (6 / v)) hab
  refine hb2.trans ?_
  have hv0 : 0 < v - 1 := by linarith
  rw [show 6 / v * (v - 1)⁻¹ = 6 / (v * (v - 1)) by field_simp,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem stirlingLog_shift2 {z a : ℂ} {B : ℝ} (hz : z ≠ 0) (harg : |z.arg| ≤ 3 * π / 4)
    (ha : ‖a‖ ≤ B) (hB : 1 ≤ B) (hzB : 4 * B ≤ ‖z‖) :
    ‖stirlingLog (z + a) - stirlingLog z - a * Complex.log z - (a ^ 2 - a) / (2 * z)‖ ≤
      2 * B ^ 3 / ‖z‖ ^ 2 := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set w := a / z with hw
  have hw₀ : ‖w‖ ≤ B / ‖z‖ := by
    rw [hw, norm_div]; exact div_le_div_of_nonneg_right ha hp.le
  have hw₁ : ‖w‖ ≤ 1 / 4 := hw₀.trans ((div_le_iff₀ hp).2 (by linarith))
  have hza : z + a = z * (1 + w) := by rw [hw]; field_simp
  have hlog : Complex.log (z + a) = Complex.log z + Complex.log (1 + w) := by
    rw [hza]; exact log_mul_one_add hz harg hw₁
  set r := Complex.log (1 + w) - (w - w ^ 2 / 2) with hr
  have hrb : ‖r‖ ≤ 4 / 9 * ‖w‖ ^ 3 := norm_log_one_add_sub_quad hw₁
  have hid : stirlingLog (z + a) - stirlingLog z - a * Complex.log z - (a ^ 2 - a) / (2 * z) =
      -((a - 1 / 2) * w ^ 2 / 2) + (z + a - 1 / 2) * r := by
    unfold stirlingLog
    rw [hlog]
    have hL : Complex.log (1 + w) = w - w ^ 2 / 2 + r := by rw [hr]; ring
    rw [hL, hw]
    field_simp
    ring
  rw [hid]
  have hshift : ‖a - 1 / 2‖ ≤ 3 / 2 * B := by
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith
  have hbase : ‖z + a - 1 / 2‖ ≤ 2 * ‖z‖ := by
    calc ‖z + a - 1 / 2‖ ≤ ‖z‖ + ‖a - 1 / 2‖ := by rw [add_sub_assoc]; exact norm_add_le _ _
      _ ≤ 2 * ‖z‖ := by linarith
  have hw2 : ‖w‖ ^ 2 ≤ (B / ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw₀ 2
  have hw3 : ‖w‖ ^ 3 ≤ (B / ‖z‖) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hw₀ 3
  calc ‖-((a - 1 / 2) * w ^ 2 / 2) + (z + a - 1 / 2) * r‖
        ≤ ‖a - 1 / 2‖ * ‖w‖ ^ 2 / 2 + ‖z + a - 1 / 2‖ * ‖r‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
    _ ≤ 3 / 2 * B * (B / ‖z‖) ^ 2 / 2 + 2 * ‖z‖ * (4 / 9 * (B / ‖z‖) ^ 3) := by
        gcongr
        exact hrb.trans (by gcongr)
    _ ≤ 2 * B ^ 3 / ‖z‖ ^ 2 := by
        rw [div_pow, div_pow]
        field_simp
        nlinarith [pow_pos (by linarith : (0:ℝ) < B) 3, pow_pos hp 3]

theorem gamma_strip2 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ X : ℝ, 1 ≤ X → ∃ Y C : ℝ, 0 < Y ∧ 0 ≤ C ∧
    ∀ z : ℂ, |z.re| ≤ X → Y ≤ |z.im| →
      ∃ E : ℂ, ‖E‖ ≤ C / ‖z‖ ^ 2 ∧
        Complex.Gamma z = C₀ * Complex.exp (stirlingLog z + 1 / (12 * z) + E) := by
  obtain ⟨C₀, hC₀, hG⟩ := complexStirling
  refine ⟨C₀, hC₀, fun X hX => ?_⟩
  set N : ℕ := ⌈X⌉₊ + 1 with hN
  have hNX : X + 1 ≤ N := by
    rw [hN, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil X]
  refine ⟨8 * N + X + 8, 2 * N + 48, by positivity, by positivity, fun z hre him => ?_⟩
  have himpos : 0 < |z.im| := by linarith
  have hnz : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have hnz2 : ‖z‖ ≤ 2 * |z.im| := by
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith
  have hz8 : 8 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
  have hzk_im : ∀ k : ℕ, |z.im| ≤ ‖z + k‖ := fun k => by
    simpa only [Complex.add_im, Complex.natCast_im, add_zero] using Complex.abs_im_le_norm (z + k)
  have hzk_half : ∀ k : ℕ, ‖z‖ / 2 ≤ ‖z + k‖ := fun k => by linarith [hzk_im k]
  have hzk4 : ∀ k : ℕ, 4 ≤ ‖z + k‖ := fun k => by linarith [hzk_half k]
  have hzk : ∀ k : ℕ, z + k ≠ 0 := fun k => norm_pos_iff.1 (by linarith [hzk4 k])
  have hzk1 : ∀ k : ℕ, z + k + 1 ≠ 0 := fun k => by
    have := hzk (k + 1); push_cast at this; rwa [← add_assoc] at this
  have hargk : ∀ k : ℕ, |(z + k).arg| ≤ 3 * π / 4 := fun k => by
    refine abs_arg_le_of_re (hzk k) ?_
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero]
    have := neg_abs_le z.re
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hpos : 0 < (z + N).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [neg_abs_le z.re]
  have hR := rem_second hpos (hzk4 N)
  have htel : ∀ M : ℕ, stirlingLog (z + M) - stirlingLog z =
      ∑ k ∈ range M, (Complex.log (z + k) + stirlingIncrement (z + k)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ← ih]
      unfold stirlingIncrement
      push_cast
      rw [← add_assoc]
      ring
  have htel2 : ∀ M : ℕ, ∑ k ∈ range M, (1 / (12 * (z + k)) - 1 / (12 * (z + k + 1))) =
      1 / (12 * z) - 1 / (12 * (z + M)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ, ih]
      push_cast
      rw [← add_assoc]
      ring
  set E := ∑ k ∈ range N, stirlingIncrement (z + k) + stirlingRemainder (z + N) - 1 / (12 * z)
    with hE
  refine ⟨E, ?_, ?_⟩
  · have hdecomp : E = ∑ k ∈ range N, ((stirlingIncrement (z + k) - 1 / (12 * (z + k) ^ 2)) +
        (1 / (12 * (z + k) ^ 2) - (1 / (12 * (z + k)) - 1 / (12 * (z + k + 1))))) +
        (stirlingRemainder (z + N) - 1 / (12 * (z + N))) := by
      rw [sum_congr rfl (fun (k : ℕ) _ => show (stirlingIncrement (z + k) - 1 / (12 * (z + k) ^ 2)) +
          (1 / (12 * (z + k) ^ 2) - (1 / (12 * (z + k)) - 1 / (12 * (z + k + 1)))) =
          stirlingIncrement (z + k) - (1 / (12 * (z + k)) - 1 / (12 * (z + k + 1))) by ring),
        sum_sub_distrib, htel2, hE]
      ring
    have hterm : ∀ k ∈ range N, ‖(stirlingIncrement (z + k) - 1 / (12 * (z + k) ^ 2)) +
        (1 / (12 * (z + k) ^ 2) - (1 / (12 * (z + k)) - 1 / (12 * (z + k + 1))))‖ ≤
        2 / ‖z‖ ^ 2 := by
      intro k _
      have h1 := inc_second (hzk k) (hargk k) (hzk4 k)
      have hk := hzk_half k
      have hk1 : ‖z‖ / 2 ≤ ‖z + k + 1‖ := by
        have := hzk_half (k + 1); push_cast at this; rwa [← add_assoc] at this
      have hd : 1 / (12 * (z + k) ^ 2) - (1 / (12 * (z + k)) - 1 / (12 * (z + k + 1))) =
          1 / (12 * (z + k) ^ 2 * (z + k + 1)) := by
        field_simp [hzk k, hzk1 k]; ring
      have hcube : 1 / ‖z + k‖ ^ 3 ≤ 1 / ‖z‖ ^ 2 := by
        have h3 : (‖z‖ / 2) ^ 3 ≤ ‖z + k‖ ^ 3 := pow_le_pow_left₀ (by positivity) hk 3
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_pos hzpos 2]
      have hmid : ‖1 / (12 * (z + k) ^ 2 * (z + k + 1))‖ ≤ 1 / ‖z‖ ^ 2 := by
        rw [norm_div, norm_one, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
        have h2 : (‖z‖ / 2) ^ 2 ≤ ‖z + k‖ ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
        have : 0 ≤ ‖z‖ / 2 := by positivity
        have h3 := mul_le_mul h2 hk1 this (by positivity)
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_pos hzpos 2]
      refine (norm_add_le _ _).trans ?_
      rw [hd]
      have e : (2 : ℝ) / ‖z‖ ^ 2 = 1 / ‖z‖ ^ 2 + 1 / ‖z‖ ^ 2 := by ring
      linarith
    have hlast : ‖stirlingRemainder (z + N) - 1 / (12 * (z + N))‖ ≤ 48 / ‖z‖ ^ 2 := by
      refine hR.trans ?_
      rw [div_le_div_iff₀ (by have := hzk4 N; positivity) (by positivity)]
      have h2 : (‖z‖ / 2) ^ 2 ≤ ‖z + N‖ ^ 2 := pow_le_pow_left₀ (by positivity) (hzk_half N) 2
      nlinarith
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    have hs := (norm_sum_le _ _).trans (sum_le_sum hterm)
    rw [sum_const, card_range, nsmul_eq_mul] at hs
    calc _ ≤ N * (2 / ‖z‖ ^ 2) + 48 / ‖z‖ ^ 2 := add_le_add hs hlast
      _ = (2 * N + 48) / ‖z‖ ^ 2 := by ring
  · have hGN := hG (z + N) hpos
    have hprod := gamma_add_nat_eq_prod z hzk N
    rw [prod_eq_exp_sum_log z hzk N, hGN] at hprod
    have hne : Complex.exp (∑ k ∈ range N, Complex.log (z + k)) ≠ 0 := Complex.exp_ne_zero _
    have key : Complex.Gamma z = C₀ * Complex.exp (stirlingLog (z + N) +
        stirlingRemainder (z + N)) / Complex.exp (∑ k ∈ range N, Complex.log (z + k)) := by
      rw [eq_div_iff hne, hprod]; ring
    rw [key, mul_div_assoc, ← Complex.exp_sub]
    congr 2
    have h1 := htel N
    rw [sum_add_distrib] at h1
    rw [hE]
    linear_combination h1

def stirAff (α : ℝ) (β w : ℂ) : ℂ :=
  (α * w + β - 1 / 2) * (Real.log α + Complex.log w) - α * w + ((β ^ 2 - β) / 2 + 1 / 12) / (α * w)

theorem gamma_affine2 : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ α : ℝ, 0 < α → ∀ β : ℂ, ∀ X : ℝ, 1 ≤ X →
    ∃ Y C : ℝ, 0 < Y ∧ 0 ≤ C ∧ ∀ w : ℂ, |w.re| ≤ X → Y ≤ |w.im| →
      ∃ E : ℂ, ‖E‖ ≤ C / ‖w‖ ^ 2 ∧
        Complex.Gamma (α * w + β) = C₀ * Complex.exp (stirAff α β w + E) := by
  obtain ⟨C₀, hC₀, hG⟩ := gamma_strip2
  refine ⟨C₀, hC₀, fun α hα β X hX => ?_⟩
  obtain ⟨Y₀, C₃, hY₀, hC₃, hG'⟩ := hG (α * X + ‖β‖ + 1) (by nlinarith [norm_nonneg β])
  set B := max 1 ‖β‖ with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  have hβB : ‖β‖ ≤ B := le_max_right _ _
  set Y := max X (max ((Y₀ + ‖β‖) / α) (max (4 * B / α) (2 * ‖β‖ / α))) with hY
  refine ⟨Y, (2 * B ^ 3 + 16 * C₃ + ‖β‖) / α ^ 2, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    by positivity, fun w hre him => ?_⟩
  have hY1 : X ≤ |w.im| := (le_max_left _ _).trans him
  have hY2 : (Y₀ + ‖β‖) / α ≤ |w.im| :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans him
  have hY3 : 4 * B / α ≤ |w.im| :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans him
  have hY4 : 2 * ‖β‖ / α ≤ |w.im| :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans him
  rw [div_le_iff₀ hα] at hY2 hY3 hY4
  have hwim : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hw2 : ‖w‖ ≤ 2 * |w.im| := by
    have := Complex.norm_le_abs_re_add_abs_im w
    linarith
  have hwpos : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 hwpos
  set z := (α : ℂ) * w + β with hz
  have hzre : |z.re| ≤ α * X + ‖β‖ + 1 := by
    have : z.re = α * w.re + β.re := by simp [hz]
    rw [this]
    have h1 : |α * w.re| ≤ α * X := by rw [abs_mul, abs_of_pos hα]; nlinarith [abs_nonneg w.re]
    have h2 : |β.re| ≤ ‖β‖ := Complex.abs_re_le_norm β
    have := abs_add_le (α * w.re) β.re
    linarith
  have hzim : α * |w.im| - ‖β‖ ≤ |z.im| := by
    have : z.im = α * w.im + β.im := by simp [hz]
    rw [this]
    have h1 : |α * w.im| = α * |w.im| := by rw [abs_mul, abs_of_pos hα]
    have h2 : |β.im| ≤ ‖β‖ := Complex.abs_im_le_norm β
    have := abs_sub_abs_le_abs_add (α * w.im) β.im
    linarith [abs_sub_abs_le_abs_sub (α * w.im) (-β.im), abs_neg β.im]
  obtain ⟨E₃, hE₃, hΓ⟩ := hG' z hzre (by linarith)
  have hznorm : α * ‖w‖ / 4 ≤ ‖z‖ := by
    have := Complex.abs_im_le_norm z
    nlinarith
  have hzpos : 0 < ‖z‖ := by nlinarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
  have hαw0 : (α : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hα.ne') hw0
  have hαwn : ‖(α : ℂ) * w‖ = α * ‖w‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hα.le]
  have harg : |((α : ℂ) * w).arg| ≤ 3 * π / 4 := by
    rw [Complex.arg_real_mul _ hα]
    exact abs_arg_le_of_re hw0 (by linarith [neg_abs_le w.re])
  have hsh := stirlingLog_shift2 (a := β) hαw0 harg hβB hB1 (by
    rw [hαwn]; nlinarith [mul_le_mul_of_nonneg_left hwim hα.le])
  set Es := stirlingLog ((α : ℂ) * w + β) - stirlingLog ((α : ℂ) * w) - β * Complex.log (α * w) -
    (β ^ 2 - β) / (2 * (α * w)) with hEs
  set Er := 1 / (12 * z) - 1 / (12 * (α * w)) with hEr
  have hErb : ‖Er‖ ≤ ‖β‖ / 3 / (α ^ 2 * ‖w‖ ^ 2) := by
    have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
    have hz0' : (α : ℂ) * w + β ≠ 0 := hz0
    have e : Er = -β / (12 * ((α : ℂ) * w) * z) := by
      rw [hEr, hz]; field_simp [hα0, hw0, hz0']; ring
    rw [e, norm_div, norm_neg, norm_mul, norm_mul, hαwn, Complex.norm_ofNat,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : α * ‖w‖ * (α * ‖w‖ / 4) ≤ α * ‖w‖ * ‖z‖ := by gcongr
    nlinarith [norm_nonneg β]
  refine ⟨Es + Er + E₃, ?_, ?_⟩
  · have hEsb : ‖Es‖ ≤ 2 * B ^ 3 / (α ^ 2 * ‖w‖ ^ 2) := by
      refine hsh.trans (le_of_eq ?_)
      rw [hαwn]; ring
    have hE₃b : ‖E₃‖ ≤ 16 * C₃ / (α ^ 2 * ‖w‖ ^ 2) := by
      refine hE₃.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (α * ‖w‖ / 4) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hznorm 2
      nlinarith
    calc ‖Es + Er + E₃‖ ≤ ‖Es‖ + ‖Er‖ + ‖E₃‖ := norm_add₃_le
      _ ≤ 2 * B ^ 3 / (α ^ 2 * ‖w‖ ^ 2) + ‖β‖ / 3 / (α ^ 2 * ‖w‖ ^ 2) +
          16 * C₃ / (α ^ 2 * ‖w‖ ^ 2) := by gcongr
      _ ≤ 2 * B ^ 3 / (α ^ 2 * ‖w‖ ^ 2) + ‖β‖ / (α ^ 2 * ‖w‖ ^ 2) +
          16 * C₃ / (α ^ 2 * ‖w‖ ^ 2) := by
          gcongr
          linarith [norm_nonneg β]
      _ = (2 * B ^ 3 + 16 * C₃ + ‖β‖) / α ^ 2 / ‖w‖ ^ 2 := by
          rw [div_div]; ring
  · rw [hΓ]
    congr 2
    have hlog : Complex.log ((α : ℂ) * w) = Real.log α + Complex.log w :=
      Complex.log_ofReal_mul hα hw0
    unfold stirAff
    rw [hEs, hEr]
    unfold stirlingLog
    rw [hlog]
    field_simp
    ring

def Gtilde (A : Archimedean) (x : ℂ) : ℂ :=
  ∏ j, Complex.Gamma (A.weight j * (1 - x) + conj (A.shift j)) *
    Complex.Gamma (1 - A.weight j * x - A.shift j)

def lbeta (A : Archimedean) : ℝ := ∑ j, 2 * A.weight j * Real.log (A.weight j)

def Bsh (A : Archimedean) : ℂ := (A.degree + 1) / 2 - Complex.I * theta A

def cst (β : ℂ) : ℂ := (β ^ 2 - β) / 2 + 1 / 12

theorem stirAff_pair (α : ℝ) (hα : 0 < α) (a b w : ℂ) (hw : w ≠ 0) :
    stirAff α a w + stirAff α b w = (2 * α * w + (a + b - 1)) * (Real.log α + Complex.log w) -
      2 * α * w + (cst a + cst b) / α / w := by
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
  unfold stirAff cst
  field_simp
  ring

theorem sum_shift (A : Archimedean) :
    ∑ j, ((A.weight j + conj (A.shift j)) + (1 - A.shift j) - 1) = Bsh A - 1 / 2 := by
  have h1 : ∀ j, (A.weight j + conj (A.shift j)) + (1 - A.shift j) - 1 =
      (A.weight j : ℂ) - Complex.I * (2 * ((A.shift j).im : ℂ)) := by
    intro j
    have h := Complex.sub_conj (A.shift j)
    push_cast at h
    linear_combination -h
  have h2 : Bsh A - 1 / 2 = (∑ j, (A.weight j : ℂ)) - Complex.I * ∑ j, 2 * ((A.shift j).im : ℂ) := by
    unfold Bsh theta Archimedean.degree
    push_cast
    rw [← Finset.mul_sum (a := (2 : ℂ))]
    ring
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_sub_distrib, h2, Finset.mul_sum]

theorem exponent_identity (A : Archimedean) (w : ℂ) (hw : w ≠ 0) (hd : 0 < A.degree) :
    ∑ j, (stirAff (A.weight j) (A.weight j + conj (A.shift j)) w +
      stirAff (A.weight j) (1 - A.shift j) w) - stirAff A.degree (Bsh A) w =
      (∑ j, ((A.weight j + conj (A.shift j)) + (1 - A.shift j) - 1) * Real.log (A.weight j) -
        (Bsh A - 1 / 2) * Real.log A.degree) +
      w * (lbeta A - A.degree * Real.log A.degree) +
      ((∑ j, (cst (A.weight j + conj (A.shift j)) + cst (1 - A.shift j)) / A.weight j) -
        cst (Bsh A) / A.degree) / w := by
  have hsplit : ∀ j, stirAff (A.weight j) (A.weight j + conj (A.shift j)) w +
      stirAff (A.weight j) (1 - A.shift j) w =
      w * ((2 * A.weight j * Real.log (A.weight j) : ℝ) : ℂ) +
        ((A.weight j + conj (A.shift j)) + (1 - A.shift j) - 1) * Real.log (A.weight j) +
        (w * Complex.log w) * (2 * A.weight j) +
        Complex.log w * ((A.weight j + conj (A.shift j)) + (1 - A.shift j) - 1) -
        w * (2 * A.weight j) +
        (cst (A.weight j + conj (A.shift j)) + cst (1 - A.shift j)) / A.weight j / w := by
    intro j
    rw [stirAff_pair _ (A.hw j) _ _ w hw]
    push_cast
    ring
  have hd0 : (A.degree : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd.ne'
  have hdeg : (2 : ℂ) * ∑ j, (A.weight j : ℂ) = A.degree := by
    unfold Archimedean.degree; push_cast; rfl
  have hs := sum_shift A
  rw [Finset.sum_congr rfl fun j _ => hsplit j]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_div]
  rw [hdeg, hs]
  have e : ∑ i, ((2 * A.weight i * Real.log (A.weight i) : ℝ) : ℂ) = (lbeta A : ℂ) := by
    unfold lbeta; push_cast; rfl
  rw [e]
  set S2 := ∑ j, ((A.weight j + conj (A.shift j)) + (1 - A.shift j) - 1) *
    (Real.log (A.weight j) : ℂ)
  set S3 := ∑ j, (cst (A.weight j + conj (A.shift j)) + cst (1 - A.shift j)) / (A.weight j : ℂ)
  unfold stirAff cst
  field_simp
  ring

theorem gtilde_expand (A : Archimedean) (hd : 0 < A.degree) :
    ∃ (K eP : ℂ), K ≠ 0 ∧ ∀ X : ℝ, 1 ≤ X → ∃ Y C : ℝ, 0 < Y ∧ 0 ≤ C ∧
      ∀ w : ℂ, |w.re| ≤ X → Y ≤ |w.im| →
      ∃ E : ℂ, ‖E‖ ≤ C / ‖w‖ ^ 2 ∧
        Gtilde A (-w) = K * Complex.exp (w * (lbeta A - A.degree * Real.log A.degree)) *
          Complex.Gamma (A.degree * w + Bsh A) * Complex.exp (eP / w + E) := by
  obtain ⟨C₀, hC₀, hA⟩ := gamma_affine2
  set κ0 : ℂ := ∑ j, ((A.weight j + conj (A.shift j)) + (1 - A.shift j) - 1) *
      Real.log (A.weight j) - (Bsh A - 1 / 2) * Real.log A.degree
  set eP : ℂ := (∑ j, (cst (A.weight j + conj (A.shift j)) + cst (1 - A.shift j)) / A.weight j) -
      cst (Bsh A) / A.degree
  have hC₀' : (C₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hC₀.ne'
  have hK : (C₀ : ℂ) ^ (2 * A.r) / C₀ * Complex.exp κ0 ≠ 0 := by
    simp [hC₀', Complex.exp_ne_zero]
  refine ⟨(C₀ : ℂ) ^ (2 * A.r) / C₀ * Complex.exp κ0, eP, hK, fun X hX => ?_⟩
  have ha := fun j => hA (A.weight j) (A.hw j) ((A.weight j : ℂ) + conj (A.shift j)) X hX
  have hb := fun j => hA (A.weight j) (A.hw j) (1 - A.shift j) X hX
  choose Ya Ca hYa hCa hEa using ha
  choose Yb Cb hYb hCb hEb using hb
  obtain ⟨Y0, C0, hY0, hC0, hE0⟩ := hA A.degree hd (Bsh A) X hX
  have hsum_nonneg := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) =>
      add_nonneg (hYa j).le (hYb j).le)
  have hCsum := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => add_nonneg (hCa j) (hCb j))
  have hYpos : 0 < 1 + ∑ j, (Ya j + Yb j) + Y0 := by linarith
  have hCpos : 0 ≤ ∑ j, (Ca j + Cb j) + C0 := by linarith
  refine ⟨1 + ∑ j, (Ya j + Yb j) + Y0, ∑ j, (Ca j + Cb j) + C0, hYpos, hCpos,
    fun w hre him => ?_⟩
  have hYa' : ∀ j, Ya j ≤ |w.im| := fun j => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => add_nonneg (hYa j).le (hYb j).le)
      (Finset.mem_univ j)
    linarith [(hYb j).le]
  have hYb' : ∀ j, Yb j ≤ |w.im| := fun j => by
    have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => add_nonneg (hYa j).le (hYb j).le)
      (Finset.mem_univ j)
    linarith [(hYa j).le]
  have hY0' : Y0 ≤ |w.im| := by linarith
  have hwpos : 0 < ‖w‖ := by
    have := Complex.abs_im_le_norm w; linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 hwpos
  have hEa' := fun j => hEa j w hre (hYa' j)
  have hEb' := fun j => hEb j w hre (hYb' j)
  choose Ea hEab hΓa using hEa'
  choose Eb hEbb hΓb using hEb'
  obtain ⟨E0, hE0b, hΓ0⟩ := hE0 w hre hY0'
  refine ⟨∑ j, (Ea j + Eb j) - E0, ?_, ?_⟩
  · calc ‖∑ j, (Ea j + Eb j) - E0‖ ≤ ∑ j, (‖Ea j‖ + ‖Eb j‖) + ‖E0‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_add_le _ _)
      _ ≤ ∑ j, (Ca j / ‖w‖ ^ 2 + Cb j / ‖w‖ ^ 2) + C0 / ‖w‖ ^ 2 := by
          gcongr with j
          · exact hEab j
          · exact hEbb j
      _ = (∑ j, (Ca j + Cb j) + C0) / ‖w‖ ^ 2 := by
          rw [add_div, Finset.sum_div]
          congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
  · have hfac : ∀ j, Complex.Gamma (A.weight j * (1 - -w) + conj (A.shift j)) *
        Complex.Gamma (1 - A.weight j * -w - A.shift j) =
        (C₀ : ℂ) ^ 2 * Complex.exp ((stirAff (A.weight j) (A.weight j + conj (A.shift j)) w +
          stirAff (A.weight j) (1 - A.shift j) w) + (Ea j + Eb j)) := by
      intro j
      have e1 : (A.weight j : ℂ) * (1 - -w) + conj (A.shift j) =
          A.weight j * w + (A.weight j + conj (A.shift j)) := by ring
      have e2 : 1 - (A.weight j : ℂ) * -w - A.shift j = A.weight j * w + (1 - A.shift j) := by ring
      rw [e1, e2, hΓa j, hΓb j, sq, mul_mul_mul_comm, ← Complex.exp_add]
      congr 2
      ring
    have hid := exponent_identity A w hw0 hd
    unfold Gtilde
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum, hΓ0, Finset.sum_add_distrib]
    rw [← pow_mul]
    have hsplit : ∑ j, (stirAff (A.weight j) (A.weight j + conj (A.shift j)) w +
        stirAff (A.weight j) (1 - A.shift j) w) =
        κ0 + w * (lbeta A - A.degree * Real.log A.degree) + eP / w +
          stirAff A.degree (Bsh A) w := by
      rw [← sub_eq_iff_eq_add, hid]
    rw [hsplit]
    field_simp
    simp only [← Complex.exp_add]
    congr 2
    field_simp
    ring

theorem sin_split (w : ℂ) : Complex.sin (π * w) =
    -(Complex.I / 2) * Complex.exp (π * w * Complex.I) +
      Complex.I / 2 * Complex.exp (-(π * w * Complex.I)) := by
  have h := Complex.two_sin (π * w)
  rw [neg_mul] at h
  linear_combination h / 2

theorem weight_sum (A : Archimedean) : ∑ j, (A.weight j : ℂ) = A.degree / 2 := by
  unfold Archimedean.degree; push_cast; ring

theorem sin_prod_expand (A : Archimedean) (hd : 0 < A.degree) :
    ∃ (c₁ c₂ : ℂ) (η C : ℝ), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ 0 < η ∧ 0 ≤ C ∧ ∀ x : ℂ,
      ‖∏ j, Complex.sin (π * (A.weight j * x + A.shift j)) -
          c₁ * Complex.exp (-(π * A.degree / 2 * Complex.I * x)) -
          c₂ * Complex.exp (π * A.degree / 2 * Complex.I * x)‖ ≤
        C * Real.exp (π * (A.degree / 2 - η) * |x.im|) := by
  classical
  have hr : (Finset.univ : Finset (Fin A.r)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : A.degree = 0 := by unfold Archimedean.degree; rw [h]; simp
    linarith
  set m := Finset.univ.inf' hr A.weight with hm
  have hm0 : 0 < m := by
    rw [hm, Finset.lt_inf'_iff]; exact fun j _ => A.hw j
  have hmle : ∀ j, m ≤ A.weight j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  set M := ∑ j, A.shift j with hM
  set c₂ : ℂ := (-(Complex.I / 2)) ^ A.r * Complex.exp (π * M * Complex.I)
  set c₁ : ℂ := (Complex.I / 2) ^ A.r * Complex.exp (-(π * M * Complex.I))
  set K := Real.exp (π * ∑ j, |(A.shift j).im|)
  refine ⟨c₁, c₂, 2 * m, K, by simp [c₁, Complex.exp_ne_zero, Complex.I_ne_zero],
    by simp [c₂, Complex.exp_ne_zero, Complex.I_ne_zero], by linarith, (Real.exp_pos _).le,
    fun x => ?_⟩
  set z : Fin A.r → ℂ := fun j => A.weight j * x + A.shift j
  set f : Fin A.r → ℂ := fun j => -(Complex.I / 2) * Complex.exp (π * z j * Complex.I)
  set g : Fin A.r → ℂ := fun j => Complex.I / 2 * Complex.exp (-(π * z j * Complex.I))
  set F : Finset (Fin A.r) → ℂ := fun t => (∏ i ∈ t, f i) * ∏ i ∈ Finset.univ \ t, g i
  have hsplit : ∏ j, Complex.sin (π * (A.weight j * x + A.shift j)) =
      ∑ t ∈ (Finset.univ : Finset (Fin A.r)).powerset, F t := by
    rw [← Finset.prod_add]
    exact Finset.prod_congr rfl fun j _ => sin_split _
  have hZ : ∑ j, z j = A.degree / 2 * x + M := by
    simp only [z, Finset.sum_add_distrib, ← Finset.sum_mul, weight_sum, hM]
  have hFu : F Finset.univ = c₂ * Complex.exp (π * A.degree / 2 * Complex.I * x) := by
    simp only [F, f, c₂, Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    rw [← Finset.sum_mul, ← Finset.mul_sum, hZ]
    ring
  have hFe : F ∅ = c₁ * Complex.exp (-(π * A.degree / 2 * Complex.I * x)) := by
    simp only [F, g, c₁, Finset.sdiff_empty, Finset.prod_empty, one_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hZ]
    ring
  set P := (Finset.univ : Finset (Fin A.r)).powerset
  have hu : Finset.univ ∈ P := Finset.mem_powerset_self _
  have he : (∅ : Finset (Fin A.r)) ∈ P.erase Finset.univ :=
    Finset.mem_erase.2 ⟨(Finset.univ_nonempty_iff.2 ⟨hr.choose⟩).ne_empty.symm,
      Finset.empty_mem_powerset _⟩
  have hsum : ∑ t ∈ P, F t = F Finset.univ + (F ∅ + ∑ t ∈ (P.erase Finset.univ).erase ∅, F t) := by
    rw [← Finset.add_sum_erase _ _ hu, ← Finset.add_sum_erase _ _ he]
  rw [hsplit, hsum, hFu, hFe]
  have hrest : ∀ t ∈ (P.erase Finset.univ).erase ∅,
      ‖F t‖ ≤ (1 / 2) ^ A.r * (K * Real.exp (π * (A.degree / 2 - 2 * m) * |x.im|)) := by
    intro t ht
    have ht1 : t ≠ ∅ := (Finset.mem_erase.1 ht).1
    have ht2 : t ≠ Finset.univ := (Finset.mem_erase.1 (Finset.mem_erase.1 ht).2).1
    have htn : t.Nonempty := Finset.nonempty_iff_ne_empty.2 ht1
    have hcn : (Finset.univ \ t).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.sdiff_eq_empty_iff_subset]
      exact fun h => ht2 (Finset.eq_univ_of_forall fun j => h (Finset.mem_univ j))
    have hnf : ∀ i, ‖f i‖ = 1 / 2 * Real.exp (-(π * (z i).im)) := by
      intro i; simp only [f, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat,
        Complex.norm_exp]
      congr 2; simp [Complex.mul_re, Complex.mul_im]
    have hng : ∀ i, ‖g i‖ = 1 / 2 * Real.exp (π * (z i).im) := by
      intro i; simp only [g, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat,
        Complex.norm_exp]
      congr 2; simp [Complex.mul_re, Complex.mul_im]
    have hnorm : ‖F t‖ = (1 / 2) ^ A.r *
        Real.exp (π * (∑ i ∈ Finset.univ \ t, (z i).im - ∑ i ∈ t, (z i).im)) := by
      simp only [F, norm_mul, norm_prod, hnf, hng, Finset.prod_mul_distrib, Finset.prod_const,
        ← Real.exp_sum]
      rw [mul_mul_mul_comm, ← pow_add, ← Real.exp_add, add_comm (Finset.card t),
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t), Finset.card_univ,
        Fintype.card_fin]
      congr 2
      simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hnorm]
    gcongr
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hzim : ∀ i, (z i).im = A.weight i * x.im + (A.shift i).im := by
      intro i; simp [z, Complex.mul_im]
    simp only [hzim, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hw1 : ∑ i ∈ t, A.weight i + ∑ i ∈ Finset.univ \ t, A.weight i = A.degree / 2 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ t)]
      unfold Archimedean.degree; ring
    have hwt : m ≤ ∑ i ∈ t, A.weight i := by
      obtain ⟨j, hj⟩ := htn
      exact (hmle j).trans (Finset.single_le_sum (fun i _ => (A.hw i).le) hj)
    have hwc : m ≤ ∑ i ∈ Finset.univ \ t, A.weight i := by
      obtain ⟨j, hj⟩ := hcn
      exact (hmle j).trans (Finset.single_le_sum (fun i _ => (A.hw i).le) hj)
    have him1 : |(∑ i ∈ Finset.univ \ t, A.weight i - ∑ i ∈ t, A.weight i) * x.im| ≤
        (A.degree / 2 - 2 * m) * |x.im| := by
      rw [abs_mul]
      gcongr
      rw [abs_le]; constructor <;> linarith
    have him2 : |∑ i ∈ Finset.univ \ t, (A.shift i).im - ∑ i ∈ t, (A.shift i).im| ≤
        ∑ j, |(A.shift j).im| := by
      rw [← Finset.sum_sdiff (Finset.subset_univ t)]
      refine (abs_sub _ _).trans ?_
      gcongr <;> exact Finset.abs_sum_le_sum_abs _ _
    have := le_abs_self ((∑ i ∈ Finset.univ \ t, A.weight i - ∑ i ∈ t, A.weight i) * x.im)
    have := le_abs_self (∑ i ∈ Finset.univ \ t, (A.shift i).im - ∑ i ∈ t, (A.shift i).im)
    nlinarith [Real.pi_pos]
  have hcard : ((P.erase Finset.univ).erase ∅).card ≤ 2 ^ A.r := by
    refine (Finset.card_erase_le).trans ((Finset.card_erase_le).trans (le_of_eq ?_))
    rw [Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  calc _ = ‖∑ t ∈ (P.erase Finset.univ).erase ∅, F t‖ := by ring_nf
    _ ≤ ∑ t ∈ (P.erase Finset.univ).erase ∅, ‖F t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ (P.erase Finset.univ).erase ∅,
          (1 / 2) ^ A.r * (K * Real.exp (π * (A.degree / 2 - 2 * m) * |x.im|)) :=
        Finset.sum_le_sum hrest
    _ ≤ K * Real.exp (π * (A.degree / 2 - 2 * m) * |x.im|) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        have h2 : ((((P.erase Finset.univ).erase ∅).card : ℝ)) * (1 / 2) ^ A.r ≤ 1 := by
          have : ((((P.erase Finset.univ).erase ∅).card : ℝ)) ≤ 2 ^ A.r := by exact_mod_cast hcard
          calc _ ≤ (2 : ℝ) ^ A.r * (1 / 2) ^ A.r := by gcongr
            _ = 1 := by rw [← mul_pow]; norm_num
        have : 0 ≤ K * Real.exp (π * (A.degree / 2 - 2 * m) * |x.im|) := by positivity
        nlinarith

theorem norm_exp_vertical (a t : ℝ) (ht : 0 < t) (E : ℂ) :
    ‖Complex.exp (stirlingVerticalLog a t + E)‖ = t ^ (a - 1 / 2) * Real.exp (-(π * t / 2)) *
      Real.exp E.re := by
  rw [Complex.norm_exp, Real.rpow_def_of_pos ht, ← Real.exp_add, ← Real.exp_add]
  congr 1
  unfold stirlingVerticalLog
  simp [Complex.mul_re, Complex.sub_re]
  ring

theorem gamma_norm_pos_im : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → ∃ T C₁ : ℝ, 0 < T ∧ 0 < C₁ ∧
    ∀ a t : ℝ, -X ≤ a → a ≤ X → T ≤ t →
      C₁ * (t ^ (a - 1 / 2) * Real.exp (-(π * t / 2))) ≤ ‖Complex.Gamma (a + t * Complex.I)‖ ∧
      ‖Complex.Gamma (a + t * Complex.I)‖ ≤ C * (t ^ (a - 1 / 2) * Real.exp (-(π * t / 2))) := by
  obtain ⟨C, hC, hV⟩ := complexStirling_vertical
  refine ⟨C * Real.exp 1, by positivity, fun X hX => ?_⟩
  set N : ℕ := ⌈X⌉₊ + 1 with hN
  have hNX : X + 1 ≤ N := by
    rw [hN, Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil X]
  set B := X + N + 1 with hB
  refine ⟨2 * B + (4 * B ^ 2 + 2 * B + 8), C * Real.exp (-1) / 2 ^ N, by positivity,
    by positivity, fun a t ha1 ha2 ht => ?_⟩
  have ht0 : 0 < t := by nlinarith
  have hB1 : 0 < B := by positivity
  have ha' : -1 < a + N := by linarith
  have haB : |a + N| + 1 ≤ B := by
    rw [abs_of_nonneg (by linarith)]; linarith
  obtain ⟨E, hE, hΓ⟩ := hV (a + N) t B ha' haB (by nlinarith)
  have hE1 : ‖E‖ ≤ 1 := by
    refine hE.trans ?_
    rw [div_le_one ht0]
    linarith
  have hEre : |E.re| ≤ 1 := (Complex.abs_re_le_norm E).trans hE1
  set z : ℂ := a + t * Complex.I with hz
  have hzk : ∀ k : ℕ, z + k ≠ 0 := by
    intro k h
    have := congrArg Complex.im h
    simp [hz] at this
    linarith
  have hprod := gamma_add_nat_eq_prod z hzk N
  have hzN : z + N = ((a + N : ℝ) : ℂ) + t * Complex.I := by rw [hz]; push_cast; ring
  rw [hzN, hΓ] at hprod
  have hnorm := congrArg norm hprod
  rw [norm_mul, norm_mul, norm_exp_vertical _ _ ht0, Complex.norm_of_nonneg hC.le,
    norm_prod] at hnorm
  have hlow : ∀ k ∈ Finset.range N, t ≤ ‖z + k‖ := by
    intro k _
    have := Complex.abs_im_le_norm (z + k)
    simpa [hz, abs_of_pos ht0] using this
  have hup : ∀ k ∈ Finset.range N, ‖z + k‖ ≤ 2 * t := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    calc ‖z + k‖ ≤ |(z + k).re| + |(z + k).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |a + k| + t := by simp [hz, abs_of_pos ht0]
      _ ≤ 2 * t := by
          have : |a + k| ≤ X + N := by
            rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
          have : X + N ≤ t := by nlinarith
          linarith
  have hP1 : t ^ N ≤ ∏ k ∈ Finset.range N, ‖z + k‖ := by
    calc t ^ N = ∏ _k ∈ Finset.range N, t := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (h0 := fun _ _ => ht0.le) (h1 := hlow)
  have hP2 : ∏ k ∈ Finset.range N, ‖z + k‖ ≤ (2 * t) ^ N := by
    calc _ ≤ ∏ _k ∈ Finset.range N, 2 * t :=
          Finset.prod_le_prod₀ (h0 := fun _ _ => norm_nonneg _) (h1 := hup)
      _ = (2 * t) ^ N := by simp
  have htN : t ^ ((a + N : ℝ) - 1 / 2) = t ^ (a - 1 / 2) * t ^ N := by
    rw [show (a + N : ℝ) - 1 / 2 = (a - 1 / 2) + N by ring, Real.rpow_add ht0, Real.rpow_natCast]
  rw [htN] at hnorm
  set G := ‖Complex.Gamma z‖
  set S := t ^ (a - 1 / 2) * Real.exp (-(π * t / 2))
  have hS : 0 < S := by positivity
  have he1 : Real.exp (-1) ≤ Real.exp E.re := Real.exp_le_exp.2 (by linarith [abs_le.1 hEre])
  have he2 : Real.exp E.re ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith [abs_le.1 hEre])
  have hkey : C * (S * t ^ N) * Real.exp E.re = (∏ k ∈ Finset.range N, ‖z + k‖) * G := by
    rw [← hnorm]; simp only [S]; ring
  have htNpos : 0 < t ^ N := by positivity
  constructor
  · have : C * Real.exp (-1) * S * t ^ N ≤ (2 * t) ^ N * G := by
      calc C * Real.exp (-1) * S * t ^ N ≤ C * (S * t ^ N) * Real.exp E.re := by
            have := mul_le_mul_of_nonneg_left he1 (by positivity : 0 ≤ C * (S * t ^ N))
            linarith
        _ = (∏ k ∈ Finset.range N, ‖z + k‖) * G := hkey
        _ ≤ (2 * t) ^ N * G := mul_le_mul_of_nonneg_right hP2 (norm_nonneg _)
    rw [mul_pow] at this
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  · have : t ^ N * G ≤ C * Real.exp 1 * S * t ^ N := by
      calc t ^ N * G ≤ (∏ k ∈ Finset.range N, ‖z + k‖) * G :=
            mul_le_mul_of_nonneg_right hP1 (norm_nonneg _)
        _ = C * (S * t ^ N) * Real.exp E.re := hkey.symm
        _ ≤ C * Real.exp 1 * S * t ^ N := by
            have := mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ C * (S * t ^ N))
            linarith
    nlinarith

theorem gamma_norm_bounds : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X → ∃ T C₁ : ℝ, 0 < T ∧ 0 < C₁ ∧
    ∀ a t : ℝ, -X ≤ a → a ≤ X → T ≤ |t| →
      C₁ * (|t| ^ (a - 1 / 2) * Real.exp (-(π * |t| / 2))) ≤
        ‖Complex.Gamma (a + t * Complex.I)‖ ∧
      ‖Complex.Gamma (a + t * Complex.I)‖ ≤ C * (|t| ^ (a - 1 / 2) * Real.exp (-(π * |t| / 2))) := by
  obtain ⟨C, hC, hG⟩ := gamma_norm_pos_im
  refine ⟨C, hC, fun X hX => ?_⟩
  obtain ⟨T, C₁, hT, hC₁, h⟩ := hG X hX
  refine ⟨T, C₁, hT, hC₁, fun a t ha1 ha2 ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    exact h a t ha1 ha2 ht
  · have hc : Complex.Gamma (a + t * Complex.I) = conj (Complex.Gamma (a + |t| * Complex.I)) := by
      rw [← Complex.Gamma_conj]
      congr 1
      rw [abs_of_neg h0]
      apply Complex.ext <;> simp
    rw [hc, Complex.norm_conj]
    exact h a |t| ha1 ha2 ht

end Selberg.GapTwo

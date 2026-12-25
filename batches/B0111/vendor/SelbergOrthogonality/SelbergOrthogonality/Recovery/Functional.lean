module

public import SelbergDefinitions.Recovery.Functional
public import SelbergOrthogonality.Recovery.Kernel
public import SelbergOrthogonality.Recovery.Basic
public import SelbergOrthogonality.Recovery.MainTermReflect
public import SelbergOrthogonality.Recovery.MainTermInstances
public import SelbergOrthogonality.Recovery.MainTermAsymp

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ComplexConjugate

namespace Selberg

theorem recTau_pos {d : ℕ} (hd : 2 ≤ d) : 0 < tau d := by
  unfold tau
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  apply div_pos one_pos
  nlinarith

theorem recTau_le {d : ℕ} (hd : 2 ≤ d) : tau d ≤ 1 / (4 * ((d : ℝ) / 2)) := by
  unfold tau
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
  nlinarith

theorem recW_scaled_bounded {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    BddAbove ((fun u : ℝ => u ^ tau d * |recW d L e ς u|) '' Ioi 0) := by
  have hG := mainTermGamma_twist hd L e
  have hτ0 := (recTau_pos (by omega : 2 ≤ d)).le
  have hτ1 := recTau_le (by omega : 2 ≤ d)
  obtain ⟨C₁, hC₁⟩ := mainterm_small (twistGamma d L e) ((d : ℝ) / 2) (twistOscillationShift d L e) (tau d) ς
  obtain ⟨c, hc, C₂, hC₂⟩ := mainterm_asymptotic hG hτ0 hτ1 hς
  refine ⟨max |C₁| (c + |C₂|), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu0 : 0 < u := hu
  by_cases h1 : u ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    have hb := hC₁ u hu0
    have hτu : u ^ tau d ≤ 1 := rpow_le_one hu0.le h1 hτ0
    have h4 : u ^ (2 / 5 : ℝ) ≤ 1 := rpow_le_one hu0.le h1 (by norm_num)
    calc u ^ tau d * |recW d L e ς u| ≤ 1 * (C₁ * u ^ (2 / 5 : ℝ)) :=
          mul_le_mul hτu hb (abs_nonneg _) zero_le_one
      _ ≤ |C₁| := by
          rw [one_mul]
          calc C₁ * u ^ (2 / 5 : ℝ) ≤ |C₁| * u ^ (2 / 5 : ℝ) :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
            _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
            _ = |C₁| := mul_one _
  · replace h1 := lt_of_not_ge h1
    refine le_trans ?_ (le_max_right _ _)
    have hb := hC₂ u h1.le
    have hcos := abs_cos_le_one (((d : ℝ) / 2) * (2 * π) * u ^ ((d : ℝ) / 2)⁻¹ -
      mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς)
    have hpos : 0 < u ^ tau d := rpow_pos_of_pos hu0 _
    have hW : |recW d L e ς u| ≤ c * u ^ (-tau d) + |C₂| * u ^ (-tau d) := by
      have hx : u ^ (-tau d - 1 / (4 * ((d : ℝ) / 2))) ≤ u ^ (-tau d) :=
        rpow_le_rpow_of_exponent_le h1.le (by
          have : (0 : ℝ) < 1 / (4 * ((d : ℝ) / 2)) := by
            have : (3 : ℝ) ≤ d := by exact_mod_cast hd
            positivity
          linarith)
      have hm : |c * u ^ (-tau d) * cos (((d : ℝ) / 2) * (2 * π) * u ^ ((d : ℝ) / 2)⁻¹ -
          mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς)| ≤ c * u ^ (-tau d) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < c * u ^ (-tau d))]
        exact mul_le_of_le_one_right (by positivity) hcos
      have hC : C₂ * u ^ (-tau d - 1 / (4 * ((d : ℝ) / 2))) ≤ |C₂| * u ^ (-tau d) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      unfold recW
      have := abs_sub_abs_le_abs_sub (mainW (twistGamma d L e) ((d : ℝ) / 2) (twistOscillationShift d L e)
        (tau d) ς u) (c * u ^ (-tau d) * cos (((d : ℝ) / 2) * (2 * π) * u ^ ((d : ℝ) / 2)⁻¹ -
          mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς))
      linarith
    calc u ^ tau d * |recW d L e ς u| ≤ u ^ tau d * (c * u ^ (-tau d) + |C₂| * u ^ (-tau d)) :=
          mul_le_mul_of_nonneg_left hW hpos.le
      _ = c + |C₂| := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (u ^ tau d) c, mul_comm (u ^ tau d) |C₂|,
            mul_assoc, mul_assoc, ← rpow_add hu0, add_neg_cancel, rpow_zero, mul_one, mul_one]

theorem recVnorm_pos {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    1 ≤ recVnorm d L e ς := by
  unfold recVnorm
  have hb := recW_scaled_bounded hd L e hς
  have h0 : 0 ≤ (1 : ℝ) ^ tau d * |recW d L e ς 1| := by positivity
  have := le_csSup hb ⟨1, one_pos, rfl⟩
  linarith

theorem recV_bound {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {x : ℝ}
    (hx : 0 < x) : |recV d L e ς x| ≤ x ^ (-tau d) := by
  have hN := recVnorm_pos hd L e hς
  have hb := le_csSup (recW_scaled_bounded hd L e hς) ⟨x, hx, rfl⟩
  have hN' : x ^ tau d * |recW d L e ς x| ≤ recVnorm d L e ς := by
    unfold recVnorm; linarith
  have hNpos : 0 < recVnorm d L e ς := by linarith
  unfold recV
  rw [abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc |recW d L e ς x| = x ^ (-tau d) * (x ^ tau d * |recW d L e ς x|) := by
        rw [← mul_assoc, ← rpow_add hx, neg_add_cancel, rpow_zero, one_mul]
    _ ≤ x ^ (-tau d) * recVnorm d L e ς := mul_le_mul_of_nonneg_left hN' (by positivity)

theorem recV_phase {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |recV d L e ς x - c * x ^ (-tau d) * cos (2 * π * ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2)⁻¹ -
        mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς)| ≤
        C * x ^ (-tau d - 1 / (4 * ((d : ℝ) / 2))) := by
  have hG := mainTermGamma_twist hd L e
  have hτ0 := (recTau_pos (by omega : 2 ≤ d)).le
  have hτ1 := recTau_le (by omega : 2 ≤ d)
  obtain ⟨c, hc, C, hC⟩ := mainterm_asymptotic hG hτ0 hτ1 hς
  have hN := recVnorm_pos hd L e hς
  refine ⟨c / recVnorm d L e ς, div_pos hc (by linarith), C / recVnorm d L e ς, fun x hx => ?_⟩
  have h := hC x hx
  have heq : recV d L e ς x - c / recVnorm d L e ς * x ^ (-tau d) *
      cos (2 * π * ((d : ℝ) / 2) * x ^ ((d : ℝ) / 2)⁻¹ - mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς) =
      (mainW (twistGamma d L e) ((d : ℝ) / 2) (twistOscillationShift d L e) (tau d) ς x -
        c * x ^ (-tau d) * cos ((d : ℝ) / 2 * (2 * π) * x ^ ((d : ℝ) / 2)⁻¹ -
          mainBeta ((d : ℝ) / 2) (twistOscillationShift d L e) ς)) / recVnorm d L e ς := by
    unfold recV recW
    rw [show 2 * π * ((d : ℝ) / 2) = (d : ℝ) / 2 * (2 * π) by ring]
    field_simp
  have hNpos : 0 < recVnorm d L e ς := by linarith
  rw [heq, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
  calc _ ≤ C * x ^ (-tau d - 1 / (4 * ((d : ℝ) / 2))) := h
    _ = C / recVnorm d L e ς * x ^ (-tau d - 1 / (4 * ((d : ℝ) / 2))) * recVnorm d L e ς := by
        field_simp

theorem recV_continuousOn {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) (ς : ℝ) :
    ContinuousOn (recV d L e ς) (Ioi 0) := by
  have hG := mainTermGamma_twist hd L e
  have hτ0 := (recTau_pos (by omega : 2 ≤ d)).le
  exact (mainterm_continuous hG hτ0 ς).div_const _

theorem recV_profile_integrable {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {y : ℝ}
    (hy : 0 < y) : IntegrableOn (fun x => recV d L e ς x * twistGammaProfile d L e (x * y)) (Ioi 0) := by
  have hd2 : 2 ≤ d := by omega
  have hτ := recTau_pos hd2
  have hτ1 : tau d < 1 := by
    have := recTau_le hd2
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have : 1 / (4 * ((d : ℝ) / 2)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hm : MellinConvergent (fun x => (twistGammaProfile d L e (y * x) : ℂ)) ((1 - tau d : ℝ) : ℂ) :=
    (MellinConvergent.comp_mul_left hy).mpr
      (twistGammaProfile_hasMellin hd2 L e (s := ((1 - tau d : ℝ) : ℂ)) (by simp; linarith)).1
  have hi : IntegrableOn (fun x : ℝ => x ^ (-tau d) * |twistGammaProfile d L e (x * y)|) (Ioi 0) := by
    refine IntegrableOn.congr_fun hm.norm (fun x hx => ?_) measurableSet_Ioi
    have hp : 0 < x := hx
    simp only []
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.norm_real, Real.norm_eq_abs, mul_comm y x]
    congr 2
    simp
  refine hi.mono' ?_ ?_
  · exact ((recV_continuousOn hd L e ς).mul ((twistGammaProfile_decay hd2 L e).1.comp
      (continuous_id.mul continuous_const).continuousOn (fun x hx => mul_pos hx hy))).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (recV_bound hd L e hς hx) (abs_nonneg _)

theorem recFunctional_testMinus {d : ℕ} (hd : 3 ≤ d) (L e : ℕ) {ς : ℝ} (hς : ς = 1 ∨ ς = -1) {y : ℝ}
    (hy : 0 < y) : recFunctional d L e ς (recTestMinus d L e (ς : ℂ) y) = 0 := by
  have hd2 : 2 ≤ d := by omega
  have hG := mainTermGamma_twist hd L e
  have hτ0 := (recTau_pos hd2).le
  have href := mainterm_reflect hG hτ0 hς (Φ := twistGammaProfile d L e)
    (fun s hs => twistGammaProfile_hasMellin hd2 L e hs) hy
  have hA := recV_profile_integrable hd L e hς hy
  have hB := recV_profile_integrable hd L e hς (inv_pos.mpr hy)
  unfold recFunctional recTestMinus recPsi
  have hpt : (fun x => (recV d L e ς x : ℂ) * ((twistGammaProfile d L e (x * y) : ℂ) -
      (ς : ℂ) * ((y⁻¹ : ℝ) : ℂ) * (twistGammaProfile d L e (x * y⁻¹) : ℂ))) =
      fun x => (((recV d L e ς x * twistGammaProfile d L e (x * y)) -
        ς * y⁻¹ * (recV d L e ς x * twistGammaProfile d L e (x * y⁻¹)) : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [hpt, integral_complex_ofReal, Complex.ofReal_re, integral_sub hA (hB.const_mul _), integral_const_mul]
  have hV : ∀ z : ℝ, ∫ x in Ioi 0, recV d L e ς x * twistGammaProfile d L e (x * z) =
      (∫ x in Ioi 0, mainW (twistGamma d L e) ((d : ℝ) / 2) (twistOscillationShift d L e) (tau d) ς x *
        twistGammaProfile d L e (x * z)) / recVnorm d L e ς := by
    intro z
    rw [← integral_div]
    congr 1
    funext x
    unfold recV recW
    ring
  rw [hV, hV, href]
  ring

theorem recFunctional_testPlus (d L e : ℕ) (ς y : ℝ) :
    recFunctional d L e ς (recTestPlus d L e (ς : ℂ) y) = 0 := by
  unfold recFunctional recTestPlus recPsi
  have hpt : (fun x => (recV d L e ς x : ℂ) * (Complex.I * ((twistGammaProfile d L e (x * y) : ℂ) +
      (ς : ℂ) * ((y⁻¹ : ℝ) : ℂ) * (twistGammaProfile d L e (x * y⁻¹) : ℂ)))) =
      fun x => Complex.I * (((recV d L e ς x * (twistGammaProfile d L e (x * y) +
        ς * y⁻¹ * twistGammaProfile d L e (x * y⁻¹))) : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [hpt, integral_const_mul, integral_complex_ofReal]
  simp

end Selberg

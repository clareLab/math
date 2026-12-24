module

public import B0095.LineIntegrals

@[expose] public section

noncomputable section

namespace B0095

open Complex Set Filter Topology MeasureTheory B0072

theorem norm_digammaPair_sub_le (t v : ℝ) :
    ‖digammaPair (((-(3 / 4) : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) -
        digammaPair (((-(3 / 4) : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.log (1 + |v|) + 4 * digammaStripConstant := by
  have hb : ∀ y : ℝ, |(digammaPair (((-(3 / 4) : ℝ) : ℂ) + (y : ℂ) * I)).re -
      Real.log (1 + (y / 2) ^ 2) / 2| ≤ digammaStripConstant ∧
      |(digammaPair (((-(3 / 4) : ℝ) : ℂ) + (y : ℂ) * I)).im| ≤ digammaStripConstant := by
    intro y
    set z : ℂ := ((-(3 / 4) : ℝ) : ℂ) + (y : ℂ) * I with hz
    have hre : z.re = -(3 / 4) := by simp [hz]
    have him : z.im = y := by simp [hz]
    have hn1 : 1 / 2 ≤ ‖z‖ := by
      have := abs_re_le_norm z
      rw [hre] at this
      norm_num at this
      linarith
    have hn2 : 1 / 2 ≤ ‖1 - z‖ := by
      have := abs_re_le_norm (1 - z)
      rw [sub_re, one_re, hre] at this
      norm_num at this
      linarith
    have := digammaPair_bound (z := z) (by rw [hre]) (by rw [hre]; norm_num) hn1 hn2
    rw [him] at this
    exact this
  have h1 := hb (t + v)
  have h2 := hb t
  have hl := abs_log_one_add_sq_sub_le ((t + v) / 2) (t / 2)
  have hab : |(t + v) / 2 - t / 2| ≤ |v| := by
    rw [show (t + v) / 2 - t / 2 = v / 2 by ring, abs_div, abs_two]
    linarith [abs_nonneg v]
  have hlog : Real.log (1 + |(t + v) / 2 - t / 2|) ≤ Real.log (1 + |v|) :=
    Real.log_le_log (by positivity) (by linarith)
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re, sub_im]
  have hre : |(digammaPair (((-(3 / 4) : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)).re -
      (digammaPair (((-(3 / 4) : ℝ) : ℂ) + (t : ℂ) * I)).re| ≤
      Real.log (1 + |v|) + 2 * digammaStripConstant := by
    rw [abs_le] at h1 h2 hl ⊢
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have him : |(digammaPair (((-(3 / 4) : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)).im -
      (digammaPair (((-(3 / 4) : ℝ) : ℂ) + (t : ℂ) * I)).im| ≤ 2 * digammaStripConstant := by
    refine (abs_sub _ _).trans ?_
    linarith [h1.2, h2.2]
  linarith

def leftLineMajorant (v : ℝ) : ℝ :=
  (vonMangoldtSum (7 / 4) + 4 * digammaStripConstant + Real.log (1 + |v|)) * (16 / (1 + v ^ 2))

theorem integrable_leftLineMajorant : Integrable leftLineMajorant := by
  have h1 := integrable_inv_one_add_sq.const_mul
    (16 * (vonMangoldtSum (7 / 4) + 4 * digammaStripConstant))
  have h2 := integrable_log_div_one_add_sq.const_mul 16
  refine (h1.add h2).congr (Eventually.of_forall fun v => ?_)
  simp only [leftLineMajorant, Pi.add_apply, div_eq_mul_inv]
  ring

def explicitRemainderConstant : ℝ := (∫ v : ℝ, leftLineMajorant v) / (2 * Real.pi)

theorem left_line {x t : ℝ} (hx : 1 ≤ x) :
    Integrable (fun y : ℝ => explicitIntegrand x t (((-(3 / 4) : ℝ) : ℂ) + y * I)) ∧
      ‖∫ y : ℝ, explicitIntegrand x t (((-(3 / 4) : ℝ) : ℂ) + y * I)‖ ≤
        x ^ (-(3 / 4) : ℝ) * ∫ v : ℝ, leftLineMajorant v := by
  have hx0 : 0 < x := by linarith
  set φ : ℝ → ℂ := fun y => explicitFactor x t (((-(3 / 4) : ℝ) : ℂ) + y * I) with hφdef
  have hφint : Integrable φ :=
    integrable_explicitFactor_line hx0 (by norm_num [abs_of_neg]) (by norm_num [abs_of_pos])
  have hφcont : Continuous φ :=
    continuous_explicitFactor_line hx0 (by norm_num) (by norm_num)
  have hcont := continuous_explicitIntegrand_line (x := x) (t := t) (σ := -(3 / 4)) hx0
    (fun y => riemannZeta_ne_zero_of_re_nonpos (by simp; norm_num) (by simp; norm_num))
    (by norm_num) (by norm_num) (by norm_num)
  set c₀ : ℂ := -(Real.log Real.pi : ℂ) + digammaPair (((-(3 / 4) : ℝ) : ℂ) + (t : ℂ) * I)
    with hc₀
  set F : ℝ → ℂ := fun y =>
    explicitIntegrand x t (((-(3 / 4) : ℝ) : ℂ) + y * I) - c₀ * φ y with hFdef
  have hFcont : Continuous F := hcont.sub (continuous_const.mul hφcont)
  have hFbound : ∀ y : ℝ, ‖F y‖ ≤ x ^ (-(3 / 4) : ℝ) * leftLineMajorant (y - t) := by
    intro y
    set z : ℂ := ((-(3 / 4) : ℝ) : ℂ) + (y : ℂ) * I with hz
    have hzre : z.re = -(3 / 4) := by simp [hz]
    have hz0 : z ≠ 0 := fun h => by rw [h, zero_re] at hzre; norm_num at hzre
    have hz1 : z ≠ 1 := fun h => by rw [h, one_re] at hzre; norm_num at hzre
    have hg1 : ∀ n : ℕ, z / 2 ≠ -n := fun n h => by
      have h' := congrArg Complex.re h
      rw [div_ofNat_re, hzre, neg_re, natCast_re] at h'
      have h8 : ((8 * n : ℕ) : ℝ) = 3 := by push_cast; linarith
      have : 8 * n = 3 := by exact_mod_cast h8
      omega
    have hg2 : ∀ n : ℕ, (1 - z) / 2 ≠ -n := fun n h => by
      have h' := congrArg Complex.re h
      rw [div_ofNat_re, sub_re, one_re, hzre, neg_re, natCast_re] at h'
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h1 : riemannZeta z ≠ 0 :=
      riemannZeta_ne_zero_of_re_nonpos (by rw [hzre]; norm_num) (by rw [hzre]; norm_num)
    have h2 : riemannZeta (1 - z) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by rw [sub_re, one_re, hzre]; norm_num)
    have he := neg_logDeriv_riemannZeta_eq hz0 hz1 hg1 hg2 h1 h2
    have hFy : F y = (logDeriv riemannZeta (1 - z) +
        (digammaPair z - digammaPair (((-(3 / 4) : ℝ) : ℂ) + (t : ℂ) * I))) * φ y := by
      simp only [hFdef, hφdef, explicitIntegrand]
      rw [← hz, he, hc₀]
      ring
    rw [hFy, norm_mul]
    have hb1 : ‖logDeriv riemannZeta (1 - z)‖ ≤ vonMangoldtSum (7 / 4) :=
      norm_logDeriv_riemannZeta_le (by norm_num) (by rw [sub_re, one_re, hzre]; norm_num)
    have hb2 : ‖digammaPair z - digammaPair (((-(3 / 4) : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        Real.log (1 + |y - t|) + 4 * digammaStripConstant := by
      have h := norm_digammaPair_sub_le t (y - t)
      have hzz : ((-(3 / 4) : ℝ) : ℂ) + ((t + (y - t) : ℝ) : ℂ) * I = z := by
        rw [hz]
        push_cast
        ring
      rwa [hzz] at h
    have hb3 : ‖φ y‖ ≤ x ^ (-(3 / 4) : ℝ) * (16 / (1 + (y - t) ^ 2)) :=
      norm_explicitFactor_line_le hx0 (by norm_num [abs_of_neg]) (by norm_num [abs_of_pos]) y
    have hsum : ‖logDeriv riemannZeta (1 - z) +
        (digammaPair z - digammaPair (((-(3 / 4) : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
        vonMangoldtSum (7 / 4) + 4 * digammaStripConstant + Real.log (1 + |y - t|) := by
      refine (norm_add_le _ _).trans ?_
      linarith
    calc _ ≤ (vonMangoldtSum (7 / 4) + 4 * digammaStripConstant + Real.log (1 + |y - t|)) *
          (x ^ (-(3 / 4) : ℝ) * (16 / (1 + (y - t) ^ 2))) :=
          mul_le_mul hsum hb3 (norm_nonneg _) (by
            have := vonMangoldtSum_nonneg (7 / 4)
            have : 0 ≤ digammaStripConstant := by
              unfold digammaStripConstant
              have := digammaConstant_nonneg
              positivity
            have : 0 ≤ Real.log (1 + |y - t|) := Real.log_nonneg (by linarith [abs_nonneg (y - t)])
            positivity)
      _ = _ := by unfold leftLineMajorant; ring
  have hmaj : Integrable fun y : ℝ => x ^ (-(3 / 4) : ℝ) * leftLineMajorant (y - t) :=
    (integrable_leftLineMajorant.comp_sub_right t).const_mul _
  have hFint : Integrable F :=
    hmaj.mono' hFcont.aestronglyMeasurable (Eventually.of_forall hFbound)
  have hφzero : ∫ y : ℝ, φ y = 0 := by
    have hsub := integral_sub_right_eq_self (μ := volume) (fun v : ℝ =>
      (x : ℂ) ^ (((-(3 / 4) : ℝ) : ℂ) + v * I) * mellinKernel (((-(3 / 4) : ℝ) : ℂ) + v * I)) t
    have hpt : ∀ y : ℝ, φ y = (x : ℂ) ^ (((-(3 / 4) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I) *
        mellinKernel (((-(3 / 4) : ℝ) : ℂ) + ((y - t : ℝ) : ℂ) * I) := by
      intro y
      simp only [hφdef, explicitFactor]
      rw [line_sub_eq]
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    beta_reduce at hsub
    rw [hsub]
    have hk := integral_mellinKernel_left (u := x⁻¹) (inv_pos.mpr hx0)
      (inv_le_one_of_one_le₀ hx)
    rw [← hk]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [ofReal_inv_cpow_neg hx0]
  have hsplit : (fun y : ℝ => explicitIntegrand x t (((-(3 / 4) : ℝ) : ℂ) + y * I)) =
      fun y => F y + c₀ * φ y := by
    funext y
    simp only [hFdef]
    ring
  refine ⟨by rw [hsplit]; exact hFint.add (hφint.const_mul c₀), ?_⟩
  rw [hsplit, integral_add hFint (hφint.const_mul c₀), integral_const_mul, hφzero, mul_zero,
    add_zero]
  calc ‖∫ y : ℝ, F y‖ ≤ ∫ y : ℝ, x ^ (-(3 / 4) : ℝ) * leftLineMajorant (y - t) :=
        norm_integral_le_of_norm_le hmaj (Eventually.of_forall hFbound)
    _ = x ^ (-(3 / 4) : ℝ) * ∫ v : ℝ, leftLineMajorant v := by
        rw [integral_const_mul, integral_sub_right_eq_self]

theorem explicit_formula {x t : ℝ} (hx : 1 ≤ x) :
    ‖zeroSum x t - (-(1 / 2) * (x : ℂ) ^ ((-(1 / 2) : ℂ) + t * I) * primeSum x t +
        (1 / 2) * (x : ℂ) ^ ((-1 : ℂ) + t * I) * (-logDeriv riemannZeta (leftPole t)))‖ ≤
      16 * x ^ (1 / 2 : ℝ) / (1 + t ^ 2) + explicitRemainderConstant * x ^ (-(5 / 4) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hx0' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
  obtain ⟨hRi, hRv⟩ := integral_explicitIntegrand_right (t := t) hx0
  obtain ⟨hLi, hLb⟩ := left_line (t := t) hx
  have hc := contour_limit hx hRi hLi
  set R := ∫ y : ℝ, explicitIntegrand x t (((5 / 4 : ℝ) : ℂ) + y * I) with hR
  set L := ∫ y : ℝ, explicitIntegrand x t (((-(3 / 4) : ℝ) : ℂ) + y * I) with hL
  set Z := zeroSum x t
  set S := primeSum x t
  set Λ' := -logDeriv riemannZeta (leftPole t)
  set K := mellinKernel (1 - t * I)
  set w : ℂ := (x : ℂ) ^ ((1 / 2 : ℂ) - t * I) with hw
  set w' : ℂ := (x : ℂ) ^ ((-(1 / 2) : ℂ) + t * I) with hw'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hπ
  have hc1 : explicitFactor x t 1 = (x : ℂ) ^ ((1 : ℂ) - t * I) * K := rfl
  have hRL : R - L = 2 * Real.pi * (explicitFactor x t 1 + Λ' * (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 -
      w * Z) := by
    apply mul_left_cancel₀ I_ne_zero
    rw [hc]
    ring
  have E1 : w * Z = explicitFactor x t 1 + Λ' * (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 - S / 2 +
      L / (2 * Real.pi) := by
    have e1 : w * Z = explicitFactor x t 1 + Λ' * (x : ℂ) ^ (-(1 / 2) : ℂ) / 2 -
        (R - L) / (2 * Real.pi) := by
      rw [hRL, mul_div_cancel_left₀ _ h2π]
      ring
    rw [e1, hRv, sub_div, mul_comm (2 : ℂ) (Real.pi : ℂ), mul_div_mul_left S 2 hπ]
    ring
  have E3 : w' * w = 1 := by
    rw [hw', hw, ← cpow_add _ _ hx0',
      show (-(1 / 2) : ℂ) + t * I + ((1 / 2 : ℂ) - t * I) = 0 by ring, cpow_zero]
  have E4 : w' * (x : ℂ) ^ ((1 : ℂ) - t * I) = (x : ℂ) ^ (1 / 2 : ℂ) := by
    rw [hw', ← cpow_add _ _ hx0']
    congr 1
    ring
  have E5 : w' * (x : ℂ) ^ (-(1 / 2) : ℂ) = (x : ℂ) ^ ((-1 : ℂ) + t * I) := by
    rw [hw', ← cpow_add _ _ hx0']
    congr 1
    ring
  have key : Z - (-(1 / 2) * w' * S + (1 / 2) * (x : ℂ) ^ ((-1 : ℂ) + t * I) * Λ') =
      (x : ℂ) ^ (1 / 2 : ℂ) * K + w' * (L / (2 * Real.pi)) := by
    rw [hc1] at E1
    linear_combination (-Z) * E3 + w' * E1 + K * E4 + (Λ' / 2) * E5
  rw [key]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    have hk := norm_mellinKernel_one_sub t
    have : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    rw [this]
    calc x ^ (1 / 2 : ℝ) * ‖K‖ ≤ x ^ (1 / 2 : ℝ) * (16 / (1 + t ^ 2)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  · rw [norm_mul, hw', norm_cpow_eq_rpow_re_of_pos hx0, norm_div, Complex.norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hre : ((-(1 / 2) : ℂ) + t * I).re = -(1 / 2) := by simp
    rw [hre]
    have hp : x ^ (-(1 / 2) : ℝ) * x ^ (-(3 / 4) : ℝ) = x ^ (-(5 / 4) : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    unfold explicitRemainderConstant
    have hpos : 0 < 2 * Real.pi := by positivity
    calc x ^ (-(1 / 2) : ℝ) * (‖L‖ / (2 * Real.pi)) ≤
        x ^ (-(1 / 2) : ℝ) *
          (x ^ (-(3 / 4) : ℝ) * (∫ v : ℝ, leftLineMajorant v) / (2 * Real.pi)) := by
          gcongr
      _ = _ := by rw [← hp]; ring

end B0095

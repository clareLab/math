module

public import SelbergOrthogonality.GapTwo.Critical

@[expose] public section

noncomputable section
open Real Filter Asymptotics Topology

namespace Selberg.GapTwo

variable {d q : ℝ} {f : Phase}

def zcrit (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ :=
  critPt d q f ξ / (C₀ d q f * ξ ^ (d * f.lexp / (d * f.lexp - 1))) - 1

theorem eps_pow_dk (_hdk : 1 < d * f.lexp) {ξ : ℝ} (hξ : 0 < ξ) :
    (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (d * f.lexp) = (ξ ^ (d * f.lexp / (d * f.lexp - 1)))⁻¹ := by
  rw [← rpow_mul hξ.le, ← rpow_neg hξ.le]
  congr 1
  ring

theorem eps_pow_gen (_hdk : 1 < d * f.lexp) {ξ : ℝ} (hξ : 0 < ξ) (a : ℝ) :
    (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ a = ξ ^ (-(a / (d * f.lexp - 1))) := by
  rw [← rpow_mul hξ.le]
  congr 1
  ring

theorem crit_y_eq (hdk : 1 < d * f.lexp) (hC : 0 < C₀ d q f) {ξ : ℝ} (hξ : 0 < ξ) :
    critPt d q f ξ * (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (d * f.lexp) = C₀ d q f * (1 + zcrit d q f ξ) := by
  rw [zcrit, eps_pow_dk hdk hξ]
  have : 0 < ξ ^ (d * f.lexp / (d * f.lexp - 1)) := rpow_pos_of_pos hξ _
  field_simp
  ring

theorem zcrit_props (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∃ η : ℝ, 0 < η ∧ (zcrit d q f =O[atTop] fun ξ => ξ ^ (-η)) ∧
      ∀ᶠ ξ in atTop, (1 + zcrit d q f ξ) ^ (f.lexp - 1 / d) - 1 =
        ∑ e ∈ f.low, (-(d * (2 * π * f e * q ^ e * e * C₀ d q f ^ (e - 1 / d)))) *
          ξ ^ (-((f.lexp - e) / (d * f.lexp - 1))) * (1 + zcrit d q f ξ) ^ (e - 1 / d) := by
  obtain ⟨δ, hδ, M, hev⟩ := critPt_props hq hd hf
  have hd0 : 0 < d := by linarith
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq hd0 hf
  have hk : 0 < d * f.lexp - 1 := by linarith
  refine ⟨δ / (d * f.lexp - 1), by positivity, ?_, ?_⟩
  · refine IsBigO.of_bound (|M| / C₀ d q f) ?_
    filter_upwards [hev, eventually_gt_atTop 0] with ξ ⟨_, _, _, _, _, _, hloc, _⟩ hξ
    rw [crit_y_eq hdk hC hξ, eps_pow_gen hdk hξ] at hloc
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hξ _),
      show -(δ / (d * f.lexp - 1)) = -(δ / (d * f.lexp - 1)) from rfl]
    have h1 : |C₀ d q f * (1 + zcrit d q f ξ) - C₀ d q f| = C₀ d q f * |zcrit d q f ξ| := by
      rw [show C₀ d q f * (1 + zcrit d q f ξ) - C₀ d q f = C₀ d q f * zcrit d q f ξ by ring,
        abs_mul, abs_of_pos hC]
    rw [h1] at hloc
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]
    have := le_abs_self M
    have := rpow_pos_of_pos hξ (-(δ / (d * f.lexp - 1)))
    nlinarith
  · filter_upwards [hev, eventually_gt_atTop 0] with ξ ⟨_, _, _, hy1, _, hz, _, _⟩ hξ
    rw [crit_y_eq hdk hC hξ] at hz hy1
    have hzpos : 0 < 1 + zcrit d q f ξ := by
      by_contra h
      push Not at h
      nlinarith
    rw [scR_eq hq hd hf _ (by positivity), mul_div_cancel_left₀ _ hC.ne'] at hz
    unfold scP at hz
    have : (1 + zcrit d q f ξ) ^ (f.lexp - 1 / d) - 1 = -(d * (2 * π * ∑ e ∈ f.low,
        f e * q ^ e * (ξ ^ (-(1 / (d * f.lexp - 1)))) ^ (f.lexp - e) * e *
          (C₀ d q f * (1 + zcrit d q f ξ)) ^ (e - 1 / d))) := by
      field_simp at hz ⊢
      linarith
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [eps_pow_gen hdk hξ, Real.mul_rpow hC.le hzpos.le]
    ring

theorem hasExp_zcrit (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    HasExp (zcrit d q f) ∧ Tendsto (zcrit d q f) atTop (𝓝 0) := by
  obtain ⟨η, hη, hO, heq⟩ := zcrit_props hq hd hf
  have hdk : 1 < d * f.lexp := hf.2.1
  have hβ : f.lexp - 1 / d ≠ 0 := by
    have : 0 < d := by linarith
    have : 1 / d < f.lexp := by rw [div_lt_iff₀ this]; linarith
    linarith
  refine ⟨hasExp_of_fixed f.low _ (fun e => (f.lexp - e) / (d * f.lexp - 1)) (fun e => e - 1 / d)
    (fun e he => div_pos (by linarith [(hf.mem_low he).2]) (by linarith)) hβ hη hO heq,
    hO.trans_tendsto (tendsto_rpow_neg_atTop hη)⟩

theorem critVal_eq (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∀ᶠ ξ in atTop, critVal d q f ξ = ξ ^ (f.lexp / (d * f.lexp - 1)) / (2 * π) *
      (C₀ d q f ^ (1 / d) * (1 + zcrit d q f ξ) ^ (1 / d) - 2 * π * (f.lead * q ^ f.lexp *
        C₀ d q f ^ f.lexp * (1 + zcrit d q f ξ) ^ f.lexp + ∑ e ∈ f.low, f e * q ^ e *
          C₀ d q f ^ e * ξ ^ (-((f.lexp - e) / (d * f.lexp - 1))) * (1 + zcrit d q f ξ) ^ e)) := by
  obtain ⟨δ, hδ, M, hev⟩ := critPt_props hq hd hf
  have hd0 : 0 < d := by linarith
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq hd0 hf
  filter_upwards [hev, eventually_gt_atTop 0] with ξ ⟨_, _, _, hy1, _, _, _, _⟩ hξ
  set ε := ξ ^ (-(1 / (d * f.lexp - 1))) with hεdef
  have hε : 0 < ε := rpow_pos_of_pos hξ _
  have hy := crit_y_eq hdk hC hξ
  rw [hy] at hy1
  have hzpos : 0 < 1 + zcrit d q f ξ := by
    by_contra h
    push Not at h
    nlinarith
  have hc : 0 < ε ^ (d * f.lexp) := rpow_pos_of_pos hε _
  have hx : critPt d q f ξ = ε ^ (-(d * f.lexp)) * (C₀ d q f * (1 + zcrit d q f ξ)) := by
    rw [← hy, ← mul_assoc, mul_comm (ε ^ _), mul_assoc, ← rpow_add hε, neg_add_cancel, rpow_zero,
      mul_one]
  have hscale := realPhi_scale (d := d) (q := q) (f := f) (by linarith) hq hf.lexp_mem hε
    (mul_pos hC hzpos)
  rw [eps_pow hdk hξ, ← hx] at hscale
  unfold critVal
  rw [hscale, eps_pow_gen hdk hξ]
  unfold scV
  rw [Real.mul_rpow hC.le hzpos.le, Real.mul_rpow hC.le hzpos.le]
  simp only [neg_div, neg_neg]
  have hsum : ∑ e ∈ f.low, f e * q ^ e * ε ^ (f.lexp - e) * (C₀ d q f * (1 + zcrit d q f ξ)) ^ e =
      ∑ e ∈ f.low, f e * q ^ e * C₀ d q f ^ e * ξ ^ (-((f.lexp - e) / (d * f.lexp - 1))) *
        (1 + zcrit d q f ξ) ^ e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hεdef, eps_pow_gen hdk hξ, Real.mul_rpow hC.le hzpos.le]
    ring
  rw [hsum]
  field_simp

end Selberg.GapTwo

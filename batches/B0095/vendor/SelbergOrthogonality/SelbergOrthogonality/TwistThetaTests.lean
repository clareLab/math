module

public import SelbergOrthogonality.ComplexTheta
public import SelbergOrthogonality.TwistCompletion

@[expose] public section

noncomputable section
open Real Set Filter MeasureTheory
open scoped Classical ComplexConjugate Topology

namespace Selberg

def twistTheta (a : Coeff) (g : ℝ → ℝ) (D y : ℝ) : ℂ :=
  ∑' n : ℕ, a n * (g ((n:ℝ)*y/D) : ℂ)

def twistThetaTest (g : ℝ → ℝ) (D y : ℝ) (w phase : ℂ) (x : ℝ) : ℂ :=
  phase * (g (x*y/D) : ℂ) - conj phase * conj w * ((y⁻¹:ℝ):ℂ) * (g (x*y⁻¹/D) : ℂ)

def TwistThetaSymmetry (f : ℝ → ℂ) (w : ℂ) : Prop :=
  ∀ y > 0, f y = w * ((y⁻¹:ℝ):ℂ) * conj (f y⁻¹)

theorem twistTheta_symmetry_of_tests {a : Coeff} {g : ℝ → ℝ} {D : ℝ} {w : ℂ}
    (hsum : ∀ y > 0, Summable (fun n : ℕ => a n * (g ((n:ℝ)*y/D) : ℂ)))
    (htest : ∀ y > 0, ∀ phase : ℂ, phase = 1 ∨ phase = Complex.I →
      (∑' n : ℕ, a n * twistThetaTest g D y w phase n).re = 0) :
    TwistThetaSymmetry (twistTheta a g D) w := by
  intro y hy
  let C := conj w * ((y⁻¹:ℝ):ℂ) * twistTheta a g D y⁻¹
  have hpair (phase : ℂ) : HasSum (fun n : ℕ => a n * twistThetaTest g D y w phase n)
      (phase * twistTheta a g D y - conj phase * C) := by
    have he (n : ℕ) : a n * twistThetaTest g D y w phase n =
        phase * (a n * (g ((n:ℝ)*y/D) : ℂ)) -
          (conj phase * conj w * ((y⁻¹:ℝ):ℂ)) * (a n * (g ((n:ℝ)*y⁻¹/D) : ℂ)) := by
      unfold twistThetaTest
      ring
    simp_rw [he]
    convert ((hsum y hy).hasSum.mul_left phase).sub
      ((hsum y⁻¹ (inv_pos.mpr hy)).hasSum.mul_left (conj phase * conj w * ((y⁻¹:ℝ):ℂ))) using 1
    simp only [C, twistTheta, mul_assoc]
  have h₁ := htest y hy 1 (Or.inl rfl)
  have hI := htest y hy Complex.I (Or.inr rfl)
  rw [(hpair _).tsum_eq] at h₁ hI
  have he : twistTheta a g D y = conj C := by
    apply Complex.ext
    · simpa [sub_eq_zero] using h₁
    · simp only [Complex.conj_I, Complex.sub_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.neg_re, Complex.neg_im, zero_mul, one_mul, zero_sub,
        Complex.conj_im] at hI ⊢
      linarith
  simpa only [C, map_mul, Complex.conj_ofReal, starRingEnd_self_apply] using he

theorem twistPhaseSquare {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ η : ℂ, η^2 = w ∧ ‖η‖ = 1 := by
  let η := w ^ ((2:ℂ)⁻¹)
  have he : η^2 = w := Complex.cpow_nat_inv_pow w (by decide : (2:ℕ) ≠ 0)
  refine ⟨η, he, ?_⟩
  have hn := congrArg norm he
  rw [norm_pow, hw] at hn
  exact (sq_eq_sq₀ (norm_nonneg η) zero_le_one).mp (by simpa only [one_pow] using hn)

private theorem twist_quadraticGrowth_const (c : ℂ) : QuadraticGrowth (fun _ => c) := by
  refine ⟨1+‖c‖, by positivity, fun z => ?_⟩
  have h : (1:ℝ) ≤ (1+‖z‖)^2 := by nlinarith [norm_nonneg z]
  exact (by linarith [Real.add_one_le_exp ‖c‖] : ‖c‖ ≤ exp ‖c‖).trans
    (exp_le_exp.mpr (by nlinarith [mul_nonneg (norm_nonneg c) (sub_nonneg.mpr h)]))

theorem twistTheta_mellin {f : ℝ → ℂ} {k : ℝ} (hk : 0 < k) {w : ℂ}
    (hw : ‖w‖ = 1) (hf : ContinuousOn f (Ioi 0))
    (hd : ExpDecay (fun t : ℝ => f (t^k))) (hs : TwistThetaSymmetry f w) :
    Differentiable ℂ (mellin f) ∧ QuadraticGrowth (mellin f) ∧
      ∀ s : ℂ, mellin f s = w * conj (mellin f (1 - conj s)) := by
  obtain ⟨η, hη, hηnorm⟩ := twistPhaseSquare hw
  have hu : η * conj η = 1 := by rw [Complex.mul_conj', hηnorm]; norm_num
  have he : conj η * w = η := by rw [← hη, sq, ← mul_assoc, mul_comm (conj η) η, hu, one_mul]
  let F (t : ℝ) := conj η * f (t^k)
  have hF : ContinuousOn F (Ioi 0) := by
    apply continuousOn_const.mul
    exact hf.comp (continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt ht)))
      (fun t ht => rpow_pos_of_pos ht _)
  have hD : ExpDecay F := by
    obtain ⟨b,C,hb,hC,h⟩ := hd
    refine ⟨b,C,hb,hC,fun t ht => ?_⟩
    simpa only [F, norm_mul, Complex.norm_conj, hηnorm, one_mul] using h t ht
  have hS : ThetaConjSymmetry F k := by
    intro t ht
    have hp := rpow_pos_of_pos ht k
    have h := hs (t^k)⁻¹ (inv_pos.mpr hp)
    rw [inv_inv] at h
    change conj η * f ((1/t)^k) = _
    rw [one_div, inv_rpow ht.le, h, map_mul, starRingEnd_self_apply]
    calc
      _ = (conj η * w) * ((t^k : ℝ):ℂ) * conj (f (t^k)) := by ring
      _ = _ := by rw [he]; ring
  have hm (s : ℂ) : mellin f s = ((k:ℂ)*η) * mellin F ((k:ℂ)*s) := by
    have hk' : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hc : mellin F ((k:ℂ)*s) = conj η * mellin (fun t => f (t^k)) ((k:ℂ)*s) := by
      simpa only [smul_eq_mul] using mellin_const_smul (fun t => f (t^k)) ((k:ℂ)*s) (conj η)
    rw [hc, mellin_comp_rpow, abs_of_pos hk, Complex.real_smul, Complex.ofReal_inv,
      mul_comm (k:ℂ) s, mul_div_cancel_right₀ _ hk']
    symm
    calc
      _ = ((k:ℂ)*(k:ℂ)⁻¹)*(η*conj η)*mellin f s := by ring
      _ = _ := by rw [mul_inv_cancel₀ hk', hu, one_mul, one_mul]
  obtain ⟨hM, hreflection⟩ := mellin_entire_conj_reflect hk hF hD hS
  have hR : Differentiable ℂ (fun s : ℂ => (k:ℂ)*s) := by fun_prop
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [show mellin f = fun s => ((k:ℂ)*η) * mellin F ((k:ℂ)*s) from funext hm]
    exact (hM.comp hR).const_mul _
  · rw [show mellin f = fun s => ((k:ℂ)*η) * mellin F ((k:ℂ)*s) from funext hm]
    exact (twist_quadraticGrowth_const _).mul ((mellin_growth_conj hk hS hD).scale _)
  · rw [hm s, hm (1 - conj s), mul_sub, mul_one,
      show (k:ℂ)*conj s = conj ((k:ℂ)*s) by simp, hreflection, map_mul,
      starRingEnd_self_apply, map_mul, Complex.conj_ofReal, ← mul_assoc w]
    rw [show w * ((k:ℂ)*conj η) = ((k:ℂ)*η) by
      calc
        _ = (k:ℂ)*(conj η*w) := by ring
        _ = _ := by rw [he]]

end Selberg

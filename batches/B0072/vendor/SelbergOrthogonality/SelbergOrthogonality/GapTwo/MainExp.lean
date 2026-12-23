module

public import SelbergOrthogonality.GapTwo.CExp
public import SelbergOrthogonality.GapTwo.Legendre
public import SelbergOrthogonality.GapTwo.CritExp
public import SelbergOrthogonality.GapTwo.SaddleEst
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

noncomputable section
open Real Complex Filter Asymptotics Topology

namespace Selberg.GapTwo

variable {d q : ℝ} {f : Phase}

theorem hasExp_log_one_add {F : ℝ → ℝ} (hF : HasExp F) (h0 : Tendsto F atTop (𝓝 0)) :
    HasExp (fun x => Real.log (1 + F x)) ∧ Tendsto (fun x => Real.log (1 + F x)) atTop (𝓝 0) := by
  have h1 : AnalyticAt ℝ Real.log 1 := analyticAt_log one_pos
  have h2 : AnalyticAt ℝ (fun y : ℝ => 1 + y) 0 := analyticAt_const.add analyticAt_id
  have ha : AnalyticAt ℝ (fun y : ℝ => Real.log (1 + y)) 0 := h1.comp_of_eq h2 (by norm_num)
  obtain ⟨p, hp⟩ := ha
  refine ⟨hF.comp h0 hp, ?_⟩
  have := hp.continuousAt.tendsto.comp h0
  simp only [add_zero, Real.log_one] at this
  exact this

theorem tendsto_of_hasExp_bounded {F : ℝ → ℝ} (hF : HasExp F)
    (hb : F =O[atTop] fun _ => (1 : ℝ)) : ∃ c, Tendsto F atTop (𝓝 c) := by
  obtain ⟨P, hP⟩ := hF 1
  have hPb : (fun x => P.eval x) =O[atTop] fun x => x ^ (0 : ℝ) := by
    have h1 : (fun x => P.eval x) =O[atTop] fun _ => (1 : ℝ) := by
      have h2 : (fun x : ℝ => x ^ (-(1 : ℝ))) =O[atTop] fun _ => (1 : ℝ) :=
        (tendsto_rpow_neg_atTop one_pos).isBigO_one ℝ
      exact (hb.sub (hP.trans h2)).congr (fun x => by ring) (fun _ => rfl)
    refine h1.congr' (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.rpow_zero]
  have hpos := P.coeff_eq_zero_of_isBigO hPb
  set Q : Phase := P - Finsupp.single 0 (P 0) with hQdef
  have hQneg : ∀ e ∈ Q.support, e < 0 := by
    intro e he
    rw [Finsupp.mem_support_iff] at he
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · apply he
      rw [hQdef, Finsupp.sub_apply, hpos e hc, Finsupp.single_apply, ite_eq_right hc.ne, sub_zero]
    · apply he
      rw [hQdef, Finsupp.sub_apply, ← hc, Finsupp.single_eq_same, sub_self]
  have hQ0 := Q.tendsto_eval_of_neg hQneg
  refine ⟨P 0, ?_⟩
  have hPt : Tendsto (fun x => P.eval x) atTop (𝓝 (P 0)) := by
    have hsplit : ∀ᶠ x in atTop, P.eval x = Q.eval x + P 0 := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [hQdef, Phase.eval_sub, Phase.eval_single]
      rw [Real.rpow_zero]; ring
    have := hQ0.add_const (P 0)
    rw [zero_add] at this
    exact this.congr' (hsplit.mono fun x hx => hx.symm)
  have hd : Tendsto (fun x => F x - P.eval x) atTop (𝓝 0) :=
    hP.trans_tendsto (tendsto_rpow_neg_atTop one_pos)
  have := hd.add hPt
  simpa using this

def aCrit (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ :=
  ∑ e ∈ f.support, bc d q f ξ e * e ^ 2 - (1 / d) ^ 2

theorem bc_form (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) (e : ℝ) :
    ∀ᶠ ξ in atTop, bc d q f ξ e = 2 * π * f e * q ^ e * C₀ d q f ^ (e - 1 / d) *
      ((1 + zcrit d q f ξ) ^ (e - 1 / d) * ξ ^ (-((f.lexp - e) / (d * f.lexp - 1)))) := by
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq (by linarith) hf
  obtain ⟨-, hz0⟩ := hasExp_zcrit hq hd hf
  filter_upwards [eventually_gt_atTop 0, hz0.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
    with ξ hξ hz
  have hz' : 0 ≤ 1 + zcrit d q f ξ := by have : -1 < zcrit d q f ξ := hz; linarith
  unfold bc
  have hy : ycr d q f ξ = C₀ d q f * (1 + zcrit d q f ξ) := crit_y_eq hdk hC hξ
  rw [hy, Real.mul_rpow hC.le hz']
  unfold epsX
  rw [← Real.rpow_mul hξ.le]
  have : -(1 / (d * f.lexp - 1)) * (f.lexp - e) = -((f.lexp - e) / (d * f.lexp - 1)) := by ring
  rw [this]
  ring

theorem hasExp_bc (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) (e : ℝ) :
    HasExp (fun ξ => bc d q f ξ e) := by
  obtain ⟨hz, hz0⟩ := hasExp_zcrit hq hd hf
  exact (((hz.one_add_rpow hz0 (e - 1 / d)).mul_rpow _).const_mul _).congr
    ((bc_form hq hd hf e).mono fun ξ h => h.symm)

theorem tendsto_bc_lead (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    Tendsto (fun ξ => bc d q f ξ f.lexp) atTop (𝓝 (1 / (d * f.lexp))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [bc_lead_close hq hd hf (ε / 2) (by positivity)] with ξ h
  rw [Real.dist_eq]
  linarith [h.1]

theorem tendsto_bc_low (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) {e : ℝ} (he : e ∈ f.low) :
    Tendsto (fun ξ => bc d q f ξ e) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [bc_lead_close hq hd hf (ε / 2) (by positivity)] with ξ h
  rw [Real.dist_eq, sub_zero]
  linarith [h.2 e he]

def aInf (d : ℝ) (f : Phase) : ℝ := (d * f.lexp - 1) / d ^ 2

theorem aInf_pos (hd : 1 < d) (hf : f.Good d) : 0 < aInf d f := by
  have : 0 < d * f.lexp - 1 := by linarith [hf.2.1]
  unfold aInf; positivity

theorem hasExp_aCrit (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    HasExp (aCrit d q f) ∧ Tendsto (aCrit d q f) atTop (𝓝 (aInf d f)) := by
  classical
  have hd0 : 0 < d := by linarith
  refine ⟨(HasExp.sum _ fun e _ => (hasExp_bc hq hd hf e).mul (HasExp.const _)).sub
    (HasExp.const _), ?_⟩
  have hlim : Tendsto (fun ξ => ∑ e ∈ f.support, bc d q f ξ e * e ^ 2) atTop
      (𝓝 (∑ e ∈ f.support, (if e = f.lexp then 1 / (d * f.lexp) else 0) * e ^ 2)) := by
    refine tendsto_finsetSum _ fun e he => ?_
    by_cases hek : e = f.lexp
    · rw [ite_eq_left hek, hek]
      exact (tendsto_bc_lead hq hd hf).mul_const _
    · rw [ite_eq_right hek]
      exact (tendsto_bc_low hq hd hf (Finset.mem_erase.mpr ⟨hek, he⟩)).mul_const _
  have hval : ∑ e ∈ f.support, (if e = f.lexp then 1 / (d * f.lexp) else 0) * e ^ 2 =
      1 / (d * f.lexp) * f.lexp ^ 2 := by
    rw [Finset.sum_eq_single f.lexp]
    · rw [ite_eq_left rfl]
    · intro e _ hne; rw [ite_eq_right hne, zero_mul]
    · intro h; exact absurd hf.lexp_mem h
  rw [hval] at hlim
  have hκ := hf.lexp_pos
  have : aInf d f = 1 / (d * f.lexp) * f.lexp ^ 2 - (1 / d) ^ 2 := by
    unfold aInf; field_simp
  rw [this]
  exact hlim.sub_const _

def ell2 (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ := Real.log (1 + (aCrit d q f ξ / aInf d f - 1))

theorem hasExp_ell2 (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    HasExp (ell2 d q f) ∧ Tendsto (ell2 d q f) atTop (𝓝 0) := by
  obtain ⟨ha, hlim⟩ := hasExp_aCrit hq hd hf
  have hA := aInf_pos hd hf
  have h1 : HasExp fun ξ => aCrit d q f ξ / aInf d f - 1 :=
    ((ha.const_mul (aInf d f)⁻¹).congr (Eventually.of_forall fun ξ => by ring)).sub (HasExp.const 1)
  have h2 : Tendsto (fun ξ => aCrit d q f ξ / aInf d f - 1) atTop (𝓝 0) := by
    have := (hlim.div_const (aInf d f)).sub_const 1
    rwa [div_self hA.ne', sub_self] at this
  exact hasExp_log_one_add h1 h2

theorem hasExp_critVal_sub (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∃ c₀ : ℝ, HasExp (fun ξ => critVal d q f ξ - (Phase.T d q f).eval ξ - c₀) ∧
      Tendsto (fun ξ => critVal d q f ξ - (Phase.T d q f).eval ξ - c₀) atTop (𝓝 0) := by
  have hR : HasExp fun ξ => critVal d q f ξ - (Phase.T d q f).eval ξ :=
    (hasExp_critVal hq hd hf).sub (HasExp.eval _)
  obtain ⟨c₀, hc₀⟩ := tendsto_of_hasExp_bounded hR (T_spec hq hd hf).2
  refine ⟨c₀, hR.sub (HasExp.const c₀), ?_⟩
  have := hc₀.sub_const c₀
  rwa [sub_self] at this

end Selberg.GapTwo

module

public import SelbergOrthogonality.GapTwo.CritExp

@[expose] public section

noncomputable section
open Real Complex Filter Asymptotics
open scoped Topology

namespace Selberg.GapTwo

variable {d q : ℝ} {f g : Phase}

theorem Phase.eval_sub_flat (P : Phase) :
    (fun ξ => P.eval ξ - P.flat.eval ξ) =O[atTop] fun _ => (1 : ℝ) := by
  classical
  have hsplit : P = P.flat + P.filter (fun e => ¬ 0 < e) := by
    rw [Phase.flat]
    exact (Finsupp.filter_add_filter_not P _).symm
  have h := Phase.eval_isBigO (P.filter (fun e => ¬ 0 < e)) (A := 0) fun e he => by
    rw [Finsupp.support_filter, Finset.mem_filter] at he
    exact not_lt.1 he.2
  refine (h.congr (fun ξ => ?_) (fun ξ => ?_))
  · have := congrArg (fun Q : Phase => Q.eval ξ) hsplit
    simp only [Phase.eval_add] at this
    linarith
  · simp

theorem Phase.flat_unique {P₁ P₂ : Phase} (h₁ : ∀ e ∈ P₁.support, 0 < e)
    (h₂ : ∀ e ∈ P₂.support, 0 < e)
    (h : (fun ξ => P₁.eval ξ - P₂.eval ξ) =O[atTop] fun _ => (1 : ℝ)) : P₁ = P₂ := by
  have h' : (fun ξ => (P₁ - P₂).eval ξ) =O[atTop] fun ξ => ξ ^ (0 : ℝ) :=
    h.congr (fun ξ => by rw [Phase.eval_sub]) (fun ξ => by simp)
  have hc := (P₁ - P₂).coeff_eq_zero_of_isBigO h'
  ext e
  by_cases he : 0 < e
  · have := hc e he
    rwa [Finsupp.sub_apply, sub_eq_zero] at this
  · have e1 : P₁ e = 0 := by
      by_contra hne
      exact he (h₁ e (Finsupp.mem_support_iff.2 hne))
    have e2 : P₂ e = 0 := by
      by_contra hne
      exact he (h₂ e (Finsupp.mem_support_iff.2 hne))
    rw [e1, e2]

theorem hasExp_critVal (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) : HasExp (critVal d q f) := by
  obtain ⟨hz, hz0⟩ := hasExp_zcrit hq hd hf
  have h1 := (hz.one_add_rpow hz0 (1 / d)).const_mul (C₀ d q f ^ (1 / d))
  have h2 := (hz.one_add_rpow hz0 f.lexp).const_mul (f.lead * q ^ f.lexp * C₀ d q f ^ f.lexp)
  have h3 : HasExp fun ξ => ∑ e ∈ f.low, f e * q ^ e * C₀ d q f ^ e *
      ξ ^ (-((f.lexp - e) / (d * f.lexp - 1))) * (1 + zcrit d q f ξ) ^ e := by
    refine HasExp.sum _ fun e _ => ?_
    refine (((hz.one_add_rpow hz0 e).mul_rpow (-((f.lexp - e) / (d * f.lexp - 1)))).const_mul
      (f e * q ^ e * C₀ d q f ^ e)).congr (Eventually.of_forall fun ξ => ?_)
    ring
  have hb := (h1.sub ((h2.add h3).const_mul (2 * π))).mul_rpow (f.lexp / (d * f.lexp - 1))
  refine (hb.const_mul (1 / (2 * π))).congr ?_
  filter_upwards [critVal_eq hq hd hf] with ξ h
  rw [h]
  ring

theorem tendsto_critVal_div (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    Tendsto (fun ξ => critVal d q f ξ * ξ ^ (-(f.lexp / (d * f.lexp - 1)))) atTop
      (𝓝 (leadT d q f)) := by
  obtain ⟨-, hz0⟩ := hasExp_zcrit hq hd hf
  have hd0 : 0 < d := by linarith
  have hdk : 1 < d * f.lexp := hf.2.1
  have hκ := hf.lexp_pos
  have hC := C₀_pos hq hd0 hf
  have hz1 : ∀ c : ℝ, Tendsto (fun ξ => (1 + zcrit d q f ξ) ^ c) atTop (𝓝 1) := fun c => by
    have := (hz0.const_add 1).rpow_const (p := c) (Or.inl (by norm_num))
    simpa using this
  have hm : ∀ e ∈ f.low, Tendsto (fun ξ : ℝ => ξ ^ (-((f.lexp - e) / (d * f.lexp - 1)))) atTop (𝓝 0) :=
    fun e he => tendsto_rpow_neg_atTop (div_pos (by linarith [(hf.mem_low he).2]) (by linarith))
  have hs : Tendsto (fun ξ => ∑ e ∈ f.low, f e * q ^ e * C₀ d q f ^ e *
      ξ ^ (-((f.lexp - e) / (d * f.lexp - 1))) * (1 + zcrit d q f ξ) ^ e) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ e ∈ f.low, f e * q ^ e * C₀ d q f ^ e * 0 * 1 by simp]
    exact tendsto_finsetSum _ fun e he => ((hm e he).const_mul _).mul (hz1 e)
  have hb := (((hz1 (1 / d)).const_mul (C₀ d q f ^ (1 / d))).sub
    ((((hz1 f.lexp).const_mul (f.lead * q ^ f.lexp * C₀ d q f ^ f.lexp)).add hs).const_mul (2 * π))).const_mul
      (1 / (2 * π))
  have hval : 1 / (2 * π) * (C₀ d q f ^ (1 / d) * 1 - 2 * π * (f.lead * q ^ f.lexp * C₀ d q f ^ f.lexp * 1 + 0))
      = leadT d q f := by
    have hAC := A_mul_C₀ hq hd hf
    have hsplit : C₀ d q f ^ f.lexp = C₀ d q f ^ (f.lexp - 1 / d) * C₀ d q f ^ (1 / d) := by
      rw [← rpow_add hC]
      ring_nf
    unfold leadT
    rw [hsplit]
    have : 2 * π * f.lead * q ^ f.lexp * C₀ d q f ^ (f.lexp - 1 / d) = 1 / (d * f.lexp) := by
      calc 2 * π * f.lead * q ^ f.lexp * C₀ d q f ^ (f.lexp - 1 / d)
          = (2 * π * f.lead * q ^ f.lexp * f.lexp * C₀ d q f ^ (f.lexp - 1 / d)) / f.lexp := by
            field_simp
        _ = 1 / d / f.lexp := by rw [hAC]
        _ = 1 / (d * f.lexp) := by rw [div_div]
    rw [show 2 * π * (f.lead * q ^ f.lexp * (C₀ d q f ^ (f.lexp - 1 / d) * C₀ d q f ^ (1 / d)) * 1 + 0)
      = (2 * π * f.lead * q ^ f.lexp * C₀ d q f ^ (f.lexp - 1 / d)) * C₀ d q f ^ (1 / d) by ring, this]
    ring
  rw [hval] at hb
  refine hb.congr' ?_
  filter_upwards [critVal_eq hq hd hf, eventually_gt_atTop 0] with ξ h hξ
  rw [h]
  have : ξ ^ (f.lexp / (d * f.lexp - 1)) * ξ ^ (-(f.lexp / (d * f.lexp - 1))) = 1 := by
    rw [← rpow_add hξ, add_neg_cancel, rpow_zero]
  calc 1 / (2 * π) * (C₀ d q f ^ (1 / d) * (1 + zcrit d q f ξ) ^ (1 / d) - 2 * π *
        (f.lead * q ^ f.lexp * C₀ d q f ^ f.lexp * (1 + zcrit d q f ξ) ^ f.lexp +
          ∑ e ∈ f.low, f e * q ^ e * C₀ d q f ^ e * ξ ^ (-((f.lexp - e) / (d * f.lexp - 1))) *
            (1 + zcrit d q f ξ) ^ e))
      = 1 / (2 * π) * (C₀ d q f ^ (1 / d) * (1 + zcrit d q f ξ) ^ (1 / d) - 2 * π *
        (f.lead * q ^ f.lexp * C₀ d q f ^ f.lexp * (1 + zcrit d q f ξ) ^ f.lexp +
          ∑ e ∈ f.low, f e * q ^ e * C₀ d q f ^ e * ξ ^ (-((f.lexp - e) / (d * f.lexp - 1))) *
            (1 + zcrit d q f ξ) ^ e)) * (ξ ^ (f.lexp / (d * f.lexp - 1)) *
              ξ ^ (-(f.lexp / (d * f.lexp - 1)))) := by rw [this, mul_one]
    _ = _ := by ring

theorem T_spec (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    (∀ e ∈ (Phase.T d q f).support, 0 < e) ∧
      (fun ξ => critVal d q f ξ - (Phase.T d q f).eval ξ) =O[atTop] fun _ => (1 : ℝ) := by
  classical
  obtain ⟨P, hP⟩ := hasExp_critVal hq hd hf 0
  have hex : ∃ P : Phase, (∀ e ∈ P.support, 0 < e) ∧
      (fun ξ => critVal d q f ξ - P.eval ξ) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine ⟨P.flat, fun e he => ?_, ?_⟩
    · rw [Phase.flat, Finsupp.support_filter, Finset.mem_filter] at he
      exact he.2
    · have h1 : (fun ξ => critVal d q f ξ - P.eval ξ) =O[atTop] fun _ => (1 : ℝ) :=
        hP.congr_right fun ξ => by simp
      exact (h1.add P.eval_sub_flat).congr (fun ξ => by ring) (fun _ => rfl)
  unfold Phase.T
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem Phase.top_of_tendsto (P : Phase) {a L : ℝ}
    (h : Tendsto (fun ξ => P.eval ξ * ξ ^ (-a)) atTop (𝓝 L)) :
    (∀ e, a < e → P e = 0) ∧ P a = L := by
  classical
  have hbig : (fun ξ => P.eval ξ) =O[atTop] fun ξ => ξ ^ a := by
    have h1 : (fun ξ => P.eval ξ * ξ ^ (-a)) =O[atTop] fun ξ => ξ ^ (0 : ℝ) :=
      (h.isBigO_one ℝ).congr_right fun ξ => by simp
    refine (isBigO_mul_rpow h1 (isBigO_refl (fun ξ : ℝ => ξ ^ a) atTop)).congr' ?_
      (Eventually.of_forall fun ξ => by simp)
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    rw [mul_assoc, ← rpow_add hξ, neg_add_cancel, rpow_zero, mul_one]
  have hz := P.coeff_eq_zero_of_isBigO hbig
  refine ⟨hz, ?_⟩
  set R : Phase := P - Finsupp.single a (P a) with hR
  have hRs : ∀ e ∈ R.support, e < a := by
    intro e he
    rw [Finsupp.mem_support_iff, hR, Finsupp.sub_apply, Finsupp.single_apply] at he
    rcases lt_trichotomy e a with h1 | h1 | h1
    · exact h1
    · subst h1
      simp at he
    · rw [ite_eq_right h1.ne, hz e h1] at he
      simp at he
  obtain ⟨A, hA, hAs⟩ : ∃ A : ℝ, A < a ∧ ∀ e ∈ R.support, e ≤ A := by
    by_cases hne : R.support.Nonempty
    · exact ⟨R.support.max' hne, hRs _ (R.support.max'_mem hne), fun e he => R.support.le_max' e he⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨a - 1, by linarith, by simp [hne]⟩
  have hR0 : Tendsto (fun ξ => R.eval ξ * ξ ^ (-a)) atTop (𝓝 0) := by
    refine (isBigO_mul_rpow (R.eval_isBigO hAs) (isBigO_refl (fun ξ : ℝ => ξ ^ (-a)) atTop)).trans_tendsto ?_
    have := tendsto_rpow_neg_atTop (y := a - A) (by linarith)
    simpa [sub_eq_add_neg, add_comm] using this
  have hlim : Tendsto (fun ξ => P.eval ξ * ξ ^ (-a)) atTop (𝓝 (0 + P a)) := by
    refine (hR0.add tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with ξ hξ
    have : P = R + Finsupp.single a (P a) := by rw [hR]; abel
    conv_rhs => rw [this]
    rw [Phase.eval_add, Phase.eval_single, add_mul, mul_assoc, ← rpow_add hξ, add_neg_cancel,
      rpow_zero, mul_one]
  rw [zero_add] at hlim
  exact tendsto_nhds_unique hlim h

theorem T_top (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    (∀ e, f.lexp / (d * f.lexp - 1) < e → Phase.T d q f e = 0) ∧
      Phase.T d q f (f.lexp / (d * f.lexp - 1)) = leadT d q f := by
  obtain ⟨-, hO⟩ := T_spec hq hd hf
  have hdk : 1 < d * f.lexp := hf.2.1
  have hκ := hf.lexp_pos
  have hκs0 : 0 < f.lexp / (d * f.lexp - 1) := div_pos hκ (by linarith)
  have hlim := tendsto_critVal_div hq hd hf
  refine (Phase.T d q f).top_of_tendsto ?_
  have h0 : Tendsto (fun ξ => (critVal d q f ξ - (Phase.T d q f).eval ξ) *
      ξ ^ (-(f.lexp / (d * f.lexp - 1)))) atTop (𝓝 0) := by
    refine (isBigO_mul_rpow (hO.congr_right (fun ξ => by simp) : _ =O[atTop] fun ξ => ξ ^ (0 : ℝ))
      (isBigO_refl (fun ξ : ℝ => ξ ^ (-(f.lexp / (d * f.lexp - 1)))) atTop)).trans_tendsto ?_
    simpa using tendsto_rpow_neg_atTop hκs0
  simpa [sub_mul] using hlim.sub h0

theorem leadT_pos (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) : 0 < leadT d q f := by
  have hd0 : 0 < d := by linarith
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq hd0 hf
  unfold leadT
  have h1 : 0 < 1 - 1 / (d * f.lexp) := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hdk
  have := rpow_pos_of_pos hC (1 / d)
  positivity

theorem T_lexp (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) :
    (Phase.T d q f).lexp = f.lexp / (d * f.lexp - 1) := by
  obtain ⟨hz, htop⟩ := T_top hq hd hf
  have hmem : f.lexp / (d * f.lexp - 1) ∈ (Phase.T d q f).support := by
    rw [Finsupp.mem_support_iff, htop]
    exact (leadT_pos hq hd hf).ne'
  have hne : (Phase.T d q f).support.Nonempty := ⟨_, hmem⟩
  rw [Phase.lexp, dite_eq_left hne]
  refine le_antisymm (Finset.max'_le _ _ _ fun e he => ?_) (Finset.le_max' _ _ hmem)
  by_contra hcon
  push Not at hcon
  exact (Finsupp.mem_support_iff.1 he) (hz e hcon)

theorem T_lead (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) :
    (Phase.T d q f).lead = leadT d q f := by
  rw [Phase.lead, T_lexp hd hq hf]
  exact (T_top hq hd hf).2

theorem T_good (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) : (Phase.T d q f).Good d := by
  have hdk : 1 < d * f.lexp := hf.2.1
  have hmem : f.lexp / (d * f.lexp - 1) ∈ (Phase.T d q f).support := by
    rw [Finsupp.mem_support_iff, (T_top hq hd hf).2]
    exact (leadT_pos hq hd hf).ne'
  refine ⟨⟨_, hmem⟩, ?_, ?_, (T_spec hq hd hf).1⟩
  · rw [T_lexp hd hq hf, mul_div_assoc', lt_div_iff₀ (by linarith)]
    linarith
  · rw [T_lead hd hq hf]
    exact leadT_pos hq hd hf

def uval (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ := q * critPt d q f ξ / ξ

theorem uval_eq (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∀ᶠ ξ in atTop, uval d q f ξ =
      q * C₀ d q f * ξ ^ (1 / (d * f.lexp - 1)) * (1 + zcrit d q f ξ) := by
  have hd0 : 0 < d := by linarith
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq hd0 hf
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  have hpow : ξ ^ (d * f.lexp / (d * f.lexp - 1)) = ξ ^ (1 / (d * f.lexp - 1)) * ξ := by
    rw [← rpow_add_one hξ.ne']
    congr 1
    field_simp
    ring
  have hne : C₀ d q f * ξ ^ (d * f.lexp / (d * f.lexp - 1)) ≠ 0 :=
    (mul_pos hC (rpow_pos_of_pos hξ _)).ne'
  have hξk := rpow_pos_of_pos hξ (1 / (d * f.lexp - 1))
  unfold uval zcrit
  rw [add_sub_cancel, hpow]
  field_simp

theorem uval_isBigO (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) (l : ℝ) :
    (fun ξ => uval d q f ξ ^ l) =O[atTop] fun ξ => ξ ^ (l / (d * f.lexp - 1)) := by
  have hd0 : 0 < d := by linarith
  have hC := C₀_pos hq hd0 hf
  obtain ⟨-, hz0⟩ := hasExp_zcrit hq hd hf
  have h1 : Tendsto (fun ξ => (1 + zcrit d q f ξ) ^ l) atTop (𝓝 1) := by
    simpa using (hz0.const_add 1).rpow_const (p := l) (Or.inl (by norm_num))
  have h2 := (h1.isBigO_one ℝ).const_mul_left ((q * C₀ d q f) ^ l)
  refine (h2.mul (isBigO_refl (fun ξ : ℝ => ξ ^ (l / (d * f.lexp - 1))) atTop)).congr' ?_
    (Eventually.of_forall fun ξ => by simp)
  filter_upwards [uval_eq hq hd hf, eventually_gt_atTop 0,
    (hz0.const_add 1).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1 + 0))] with ξ hu hξ hz
  rw [hu, Real.mul_rpow (by have := rpow_pos_of_pos hξ (1 / (d * f.lexp - 1)); positivity) hz.le,
    Real.mul_rpow (mul_pos hq hC).le (rpow_pos_of_pos hξ _).le, ← rpow_mul hξ.le]
  rw [show 1 / (d * f.lexp - 1) * l = l / (d * f.lexp - 1) by ring]
  ring

theorem uval_tendsto (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    Tendsto (uval d q f) atTop atTop := by
  have hd0 : 0 < d := by linarith
  have hdk : 1 < d * f.lexp := hf.2.1
  have hC := C₀_pos hq hd0 hf
  obtain ⟨-, hz0⟩ := hasExp_zcrit hq hd hf
  have hk : 0 < 1 / (d * f.lexp - 1) := by
    have : 0 < d * f.lexp - 1 := by linarith
    positivity
  have h1 : Tendsto (fun ξ : ℝ => q * C₀ d q f / 2 * ξ ^ (1 / (d * f.lexp - 1))) atTop atTop :=
    (tendsto_rpow_atTop hk).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [uval_eq hq hd hf, eventually_gt_atTop 0,
    (hz0.const_add 1).eventually (lt_mem_nhds (by norm_num : (1:ℝ) / 2 < 1 + 0))] with ξ hu hξ hz
  rw [hu]
  have := rpow_pos_of_pos hξ (1 / (d * f.lexp - 1))
  have hqC : 0 < q * C₀ d q f := mul_pos hq hC
  have := mul_lt_mul_of_pos_left hz (mul_pos hqC this)
  linarith

theorem realPhi_sub (d q ξ x : ℝ) (f g : Phase) :
    realPhi d q g ξ x = realPhi d q f ξ x + 2 * π * (f - g).eval (q * x / ξ) := by
  unfold realPhi
  rw [Phase.eval_sub]
  ring

theorem sandwich (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) (hg : g.Good d) :
    ∀ᶠ ξ in atTop, -(f - g).eval (uval d q g ξ) ≤ critVal d q f ξ - critVal d q g ξ ∧
      critVal d q f ξ - critVal d q g ξ ≤ -(f - g).eval (uval d q f ξ) := by
  obtain ⟨_, _, _, hf'⟩ := critPt_props hq hd hf
  obtain ⟨_, _, _, hg'⟩ := critPt_props hq hd hg
  filter_upwards [hf', hg'] with ξ ⟨hf1, _, hfmax, _⟩ ⟨hg1, _, hgmax, _⟩
  have hπ : 0 < 2 * π := by positivity
  have e1 := hgmax _ hf1
  have e2 := hfmax _ hg1
  rw [realPhi_sub d q ξ _ f g] at e1
  rw [realPhi_sub d q ξ _ g f, show g - f = -(f - g) by abel, Phase.eval_neg] at e2
  unfold critVal uval
  constructor
  · rw [show q * critPt d q g ξ / ξ = q * critPt d q g ξ / ξ from rfl]
    have := e2
    field_simp
    nlinarith [this]
  · field_simp
    nlinarith [e1]

theorem agree_good (hf : f.Good d) {g : Phase} (hgpos : ∀ e ∈ g.support, 0 < e) {l : ℝ}
    (hl : l < f.lexp) (hfg : ∀ e, l < e → f e = g e) :
    g.Good d ∧ g.lexp = f.lexp ∧ g.lead = f.lead := by
  have hmem : f.lexp ∈ g.support := by
    rw [Finsupp.mem_support_iff, ← hfg _ hl]
    exact Finsupp.mem_support_iff.1 hf.lexp_mem
  have hne : g.support.Nonempty := ⟨_, hmem⟩
  have hlexp : g.lexp = f.lexp := by
    rw [Phase.lexp, dite_eq_left hne]
    refine le_antisymm (Finset.max'_le _ _ _ fun e he => ?_) (Finset.le_max' _ _ hmem)
    by_contra hcon
    push Not at hcon
    have h1 := hfg e (lt_trans hl hcon)
    have h2 : f e = 0 := by
      by_contra h
      exact (not_le.2 hcon) (hf.le_lexp (Finsupp.mem_support_iff.2 h))
    exact (Finsupp.mem_support_iff.1 he) (h1 ▸ h2)
  have hlead : g.lead = f.lead := by
    rw [Phase.lead, Phase.lead, hlexp, hfg _ hl]
  exact ⟨⟨hne, hlexp ▸ hf.2.1, hlead ▸ hf.2.2.1, hgpos⟩, hlexp, hlead⟩

theorem C₀_congr {g : Phase} (h1 : g.lexp = f.lexp) (h2 : g.lead = f.lead) :
    C₀ d q g = C₀ d q f := by
  unfold C₀
  rw [h1, h2]

def fder (f : Phase) (u : ℝ) : ℝ := ∑ e ∈ f.support, f e * e * u ^ (e - 1)

theorem hasDerivAt_eval (f : Phase) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u => f.eval u) (fder f u) u := by
  have h : HasDerivAt (fun u => ∑ e ∈ f.support, f e * u ^ e)
      (∑ e ∈ f.support, f e * (e * u ^ (e - 1))) u :=
    HasDerivAt.fun_sum fun e _ => (hasDerivAt_rpow_const (Or.inl hu.ne')).const_mul (f e)
  have e1 : (fun u => f.eval u) = fun u => ∑ e ∈ f.support, f e * u ^ e := rfl
  have e2 : fder f u = ∑ e ∈ f.support, f e * (e * u ^ (e - 1)) :=
    Finset.sum_congr rfl fun e _ => by ring
  rw [e1, e2]
  exact h

theorem fder_lower (hf : f.Good d) :
    ∀ᶠ u in atTop, f.lead * f.lexp / 2 * u ^ (f.lexp - 1) ≤ fder f u := by
  classical
  have hκ := hf.lexp_pos
  have hα := hf.lead_pos
  have hlim : Tendsto (fun u => fder f u * u ^ (1 - f.lexp)) atTop (𝓝 (f.lead * f.lexp)) := by
    have hs : Tendsto (fun u : ℝ => ∑ e ∈ f.low, f e * e * u ^ (e - f.lexp)) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ e ∈ f.low, f e * e * 0 by simp]
      refine tendsto_finsetSum _ fun e he => Tendsto.const_mul _ ?_
      have := tendsto_rpow_neg_atTop (y := f.lexp - e) (by linarith [(hf.mem_low he).2])
      simpa using this
    have := (tendsto_const_nhds (x := f.lead * f.lexp)).add hs
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    unfold fder
    rw [Phase.sum_split hf.lexp_mem (fun e => f e * e * u ^ (e - 1)), add_mul, Finset.sum_mul,
      Phase.lead]
    have hk : ∀ e : ℝ, u ^ (e - 1) * u ^ (1 - f.lexp) = u ^ (e - f.lexp) := fun e => by
      rw [← rpow_add hu]
      ring_nf
    congr 1
    · rw [mul_assoc, hk, sub_self, rpow_zero, mul_one]
    · exact Finset.sum_congr rfl fun e _ => by rw [mul_assoc (f e * e), hk]
  filter_upwards [hlim.eventually (lt_mem_nhds (by linarith [mul_pos hα hκ] :
    f.lead * f.lexp / 2 < f.lead * f.lexp)), eventually_gt_atTop 0] with u h hu
  have hpos : 0 < u ^ (f.lexp - 1) := rpow_pos_of_pos hu _
  have hinv : u ^ (1 - f.lexp) * u ^ (f.lexp - 1) = 1 := by
    rw [← rpow_add hu]
    ring_nf
    exact rpow_zero u
  have := mul_le_mul_of_nonneg_right h.le hpos.le
  rw [mul_assoc, hinv, mul_one] at this
  linarith

def uT (d q : ℝ) (f : Phase) (ξ : ℝ) : ℝ :=
  (2 * π * d * q * (ξ / q) ^ (1 - 1 / d) * fder f ξ) ^ d

theorem uT_tendsto (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) : Tendsto (uT d q f) atTop atTop := by
  have hd0 : 0 < d := by linarith
  have hκ := hf.lexp_pos
  have hα := hf.lead_pos
  have hdk : 1 < d * f.lexp := hf.2.1
  set K := 2 * π * d * q * q ^ (-(1 - 1 / d)) * (f.lead * f.lexp / 2) with hK
  have hKpos : 0 < K := by
    have := rpow_pos_of_pos hq (-(1 - 1 / d))
    positivity
  have hexp : 0 < d * f.lexp - 1 := by linarith
  have h1 : Tendsto (fun ξ : ℝ => K ^ d * ξ ^ (d * f.lexp - 1)) atTop atTop :=
    (tendsto_rpow_atTop hexp).const_mul_atTop (rpow_pos_of_pos hKpos _)
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [fder_lower hf, eventually_gt_atTop 0] with ξ hfd hξ
  have hξq : (ξ / q) ^ (1 - 1 / d) = q ^ (-(1 - 1 / d)) * ξ ^ (1 - 1 / d) := by
    rw [div_rpow hξ.le hq.le, rpow_neg hq.le]
    ring
  have hbase : K * ξ ^ (f.lexp - 1 / d) ≤ 2 * π * d * q * (ξ / q) ^ (1 - 1 / d) * fder f ξ := by
    rw [hξq, hK]
    have hsplit : ξ ^ (f.lexp - 1 / d) = ξ ^ (1 - 1 / d) * ξ ^ (f.lexp - 1) := by
      rw [← rpow_add hξ]
      ring_nf
    rw [hsplit]
    have hc : 0 ≤ 2 * π * d * q * (q ^ (-(1 - 1 / d)) * ξ ^ (1 - 1 / d)) := by
      have := rpow_pos_of_pos hq (-(1 - 1 / d))
      have := rpow_pos_of_pos hξ (1 - 1 / d)
      positivity
    have := mul_le_mul_of_nonneg_left hfd hc
    linarith
  have hlpos : 0 ≤ K * ξ ^ (f.lexp - 1 / d) := by
    have := rpow_pos_of_pos hξ (f.lexp - 1 / d)
    positivity
  unfold uT
  calc K ^ d * ξ ^ (d * f.lexp - 1) = (K * ξ ^ (f.lexp - 1 / d)) ^ d := by
        rw [Real.mul_rpow hKpos.le (rpow_pos_of_pos hξ _).le, ← rpow_mul hξ.le]
        congr 2
        field_simp
    _ ≤ _ := rpow_le_rpow hlpos hbase hd0.le

theorem uT_crit (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) :
    ∀ᶠ ξ in atTop, 0 < uT d q f ξ ∧
      HasDerivAt (realPhi d q f (uT d q f ξ)) 0 (ξ * uT d q f ξ / q) ∧
      realPhi d q f (uT d q f ξ) (ξ * uT d q f ξ / q) =
        (ξ * uT d q f ξ / q) ^ (1 / d) - 2 * π * f.eval ξ := by
  have hd0 : 0 < d := by linarith
  have hκ := hf.lexp_pos
  have hα := hf.lead_pos
  filter_upwards [fder_lower hf, eventually_gt_atTop 0] with ξ hfd hξ
  have hfpos : 0 < fder f ξ := lt_of_lt_of_le (by have := rpow_pos_of_pos hξ (f.lexp - 1); positivity) hfd
  set w := 2 * π * d * q * (ξ / q) ^ (1 - 1 / d) * fder f ξ with hw
  have hwpos : 0 < w := by
    have := rpow_pos_of_pos (div_pos hξ hq) (1 - 1 / d)
    positivity
  have hu : uT d q f ξ = w ^ d := rfl
  have hupos : 0 < uT d q f ξ := rpow_pos_of_pos hwpos _
  set x := ξ * uT d q f ξ / q with hx
  have hxpos : 0 < x := by positivity
  have harg : q * x / uT d q f ξ = ξ := by
    rw [hx]
    field_simp
  refine ⟨hupos, ?_, by unfold realPhi; rw [harg]⟩
  have hd1 := (hasDerivAt_rpow_const (p := 1 / d) (Or.inl hxpos.ne'))
  have hd2 : HasDerivAt (fun x => f.eval (q * x / uT d q f ξ))
      (fder f (q * x / uT d q f ξ) * (q / uT d q f ξ)) x := by
    have := (hasDerivAt_eval f (u := q * x / uT d q f ξ) (by positivity)).comp x
      (((hasDerivAt_id x).const_mul q).div_const (uT d q f ξ))
    convert this using 1
    · rfl
    · ring
  have h := hd1.sub (hd2.const_mul (2 * π))
  unfold realPhi
  convert h using 1
  rw [harg]
  have hxpow : x ^ (1 / d - 1) = (ξ / q) ^ (1 / d - 1) * w ^ (1 - d) := by
    rw [hx, show ξ * uT d q f ξ / q = (ξ / q) * w ^ d by rw [hu]; ring,
      Real.mul_rpow (div_pos hξ hq).le (rpow_pos_of_pos hwpos _).le, ← rpow_mul hwpos.le]
    congr 2
    field_simp
  have hq1 : (ξ / q) ^ (1 / d - 1) * (ξ / q) ^ (1 - 1 / d) = 1 := by
    rw [← rpow_add (div_pos hξ hq)]
    ring_nf
    exact rpow_zero _
  have hw1 : w ^ (1 - d) * w ^ d = w := by
    rw [← rpow_add hwpos]
    ring_nf
    exact rpow_one w
  have hwd : 0 < w ^ d := rpow_pos_of_pos hwpos _
  have hw1' : w ^ (1 - d) = w / w ^ d := by
    rw [eq_div_iff hwd.ne']
    exact hw1
  have hkey : 1 / d * (ξ / q) ^ (1 / d - 1) * w = 2 * π * q * fder f ξ := by
    rw [hw, show 1 / d * (ξ / q) ^ (1 / d - 1) * (2 * π * d * q * (ξ / q) ^ (1 - 1 / d) * fder f ξ)
      = 2 * π * q * fder f ξ * ((ξ / q) ^ (1 / d - 1) * (ξ / q) ^ (1 - 1 / d)) * (d / d) by ring,
      hq1, div_self hd0.ne', mul_one, mul_one]
  have hgoal : 1 / d * x ^ (1 / d - 1) = 2 * π * (fder f ξ * (q / uT d q f ξ)) := by
    rw [hxpow, hu, hw1']
    calc 1 / d * ((ξ / q) ^ (1 / d - 1) * (w / w ^ d))
        = (1 / d * (ξ / q) ^ (1 / d - 1) * w) / w ^ d := by ring
      _ = 2 * π * q * fder f ξ / w ^ d := by rw [hkey]
      _ = 2 * π * (fder f ξ * (q / w ^ d)) := by ring
  rw [hgoal]
  ring

theorem T_T (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) : Phase.T d q (Phase.T d q f) = f := by
  set P := Phase.T d q f with hPdef
  have hP : P.Good d := T_good hd hq hf
  obtain ⟨B, hB⟩ := isBigO_iff.1 (T_spec hq hd hf).2
  have hBev : ∀ᶠ u in atTop, |critVal d q f u - P.eval u| ≤ B := by
    filter_upwards [hB] with u hu
    simpa using hu
  obtain ⟨_, _, _, hcf⟩ := critPt_props hq hd hf
  obtain ⟨_, _, _, hcP⟩ := critPt_props hq hd hP
  have hπ : 0 < 2 * π := by positivity
  have hlow : ∀ᶠ ξ in atTop, f.eval ξ - B ≤ critVal d q P ξ := by
    filter_upwards [uT_crit hq hd hf, (uT_tendsto hq hd hf).eventually hBev,
      (uT_tendsto hq hd hf).eventually hcf, hcP, eventually_ge_atTop 1,
      (uT_tendsto hq hd hf).eventually (eventually_ge_atTop q)]
      with ξ ⟨hupos, hder, hval⟩ hBu ⟨_, _, _, _, _, _, _, huniq⟩ ⟨_, _, hPmax, _⟩ hξ hug
    set u := uT d q f ξ with hu
    set x := ξ * u / q with hx
    have hx1 : 1 ≤ x := by
      rw [hx, le_div_iff₀ hq]
      nlinarith
    have hcrit : critPt d q f u = x := (huniq x hx1 hder).symm
    have hcv : 2 * π * critVal d q f u = x ^ (1 / d) - 2 * π * f.eval ξ := by
      unfold critVal
      rw [hcrit, hval]
      field_simp
    have hqx : q * x / ξ = u := by
      rw [hx]
      field_simp
    have hm := hPmax x hx1
    unfold realPhi at hm
    rw [hqx] at hm
    have h1 := (abs_le.1 hBu).1
    unfold critVal
    rw [le_div_iff₀ hπ]
    unfold realPhi
    nlinarith
  have hup : ∀ᶠ ξ in atTop, critVal d q P ξ ≤ f.eval ξ + B := by
    filter_upwards [hcP, (uval_tendsto hq hd hP).eventually hBev,
      (uval_tendsto hq hd hP).eventually hcf, eventually_gt_atTop 0]
      with ξ ⟨hP1, _⟩ hBu ⟨_, _, hfmax, _⟩ hξ
    set xP := critPt d q P ξ with hxP
    set uP := uval d q P ξ with huP
    have hxP0 : 0 < xP := by linarith
    have hqu : q * xP / uP = ξ := by
      rw [huP, uval, ← hxP]
      field_simp
    have hm := hfmax xP hP1
    unfold realPhi at hm
    rw [hqu] at hm
    have h1 := (abs_le.1 hBu).2
    have hcvf : 2 * π * critVal d q f uP = realPhi d q f uP (critPt d q f uP) := by
      unfold critVal
      field_simp
    unfold realPhi at hcvf
    unfold critVal
    rw [div_le_iff₀ hπ]
    unfold realPhi
    rw [← hxP, show q * xP / ξ = uP by rw [huP, uval, ← hxP]]
    nlinarith
  have hO : (fun ξ => critVal d q P ξ - f.eval ξ) =O[atTop] fun _ => (1 : ℝ) := by
    refine IsBigO.of_bound |B| ?_
    filter_upwards [hlow, hup] with ξ h1 h2
    rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
    constructor <;> linarith [le_abs_self B, neg_abs_le B]
  obtain ⟨hflat, hT⟩ := T_spec hq hd hP
  exact Phase.flat_unique hflat hf.2.2.2 ((hO.sub hT).congr (fun ξ => by ring) (fun _ => rfl))

theorem T_flat_zero (hq : 0 < q) (hd : 1 < d) (hf : f.Good d) {e : ℝ} (he : e ≤ 0) :
    Phase.T d q f e = 0 := by
  by_contra h
  exact absurd ((T_spec hq hd hf).1 e (Finsupp.mem_support_iff.2 h)) (not_lt.2 he)

theorem T_congr (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) (hg : g.Good d) {l : ℝ}
    (hl : l < f.lexp) (hfg : ∀ e, l < e → f e = g e) :
    ∀ e, l / (d * f.lexp - 1) < e → Phase.T d q f e = Phase.T d q g e := by
  obtain ⟨-, hlexp, -⟩ := agree_good hf hg.2.2.2 hl hfg
  set L := max (l / (d * f.lexp - 1)) 0 with hL
  have hD : ∀ e ∈ (f - g).support, e ≤ l := by
    intro e he
    by_contra h
    push Not at h
    exact (Finsupp.mem_support_iff.1 he) (by rw [Finsupp.sub_apply, hfg e h, sub_self])
  have hDO := (f - g).eval_isBigO hD
  have h1 : (fun ξ => (f - g).eval (uval d q f ξ)) =O[atTop] fun ξ => ξ ^ (l / (d * f.lexp - 1)) :=
    (hDO.comp_tendsto (uval_tendsto hq hd hf)).trans (uval_isBigO hq hd hf l)
  have h2 : (fun ξ => (f - g).eval (uval d q g ξ)) =O[atTop] fun ξ => ξ ^ (l / (d * f.lexp - 1)) := by
    have := (hDO.comp_tendsto (uval_tendsto hq hd hg)).trans (uval_isBigO hq hd hg l)
    rwa [hlexp] at this
  have hcv : (fun ξ => critVal d q f ξ - critVal d q g ξ) =O[atTop]
      fun ξ => ξ ^ (l / (d * f.lexp - 1)) := by
    refine IsBigO.trans ?_ (h1.norm_left.add h2.norm_left)
    refine IsBigO.of_bound 1 ?_
    filter_upwards [sandwich hd hq hf hg] with ξ ⟨hlo, hhi⟩
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖(f - g).eval (uval d q f ξ)‖ +
        ‖(f - g).eval (uval d q g ξ)‖), Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg ((f - g).eval (uval d q f ξ)),
      abs_nonneg ((f - g).eval (uval d q g ξ)), neg_abs_le ((f - g).eval (uval d q f ξ)),
      le_abs_self ((f - g).eval (uval d q g ξ)), neg_abs_le ((f - g).eval (uval d q g ξ)),
      le_abs_self ((f - g).eval (uval d q f ξ))]
  have hT := (T_spec hq hd hf).2
  have hT' := (T_spec hq hd hg).2
  have hone : (fun _ : ℝ => (1 : ℝ)) =O[atTop] fun ξ => ξ ^ L :=
    (rpow_isBigO_rpow (le_max_right _ _)).congr_left fun ξ => by simp
  have hdiff : (fun ξ => (Phase.T d q f - Phase.T d q g).eval ξ) =O[atTop] fun ξ => ξ ^ L := by
    refine (((hT'.trans hone).sub (hT.trans hone)).add (hcv.trans
      (rpow_isBigO_rpow (le_max_left _ _)))).congr (fun ξ => ?_) (fun _ => rfl)
    rw [Phase.eval_sub]
    ring
  have hz := (Phase.T d q f - Phase.T d q g).coeff_eq_zero_of_isBigO hdiff
  intro e he
  by_cases he0 : 0 < e
  · have := hz e (max_lt he he0)
    rwa [Finsupp.sub_apply, sub_eq_zero] at this
  · push Not at he0
    rw [T_flat_zero hq hd hf he0, T_flat_zero hq hd hg he0]

theorem single_diff_asymp (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) {g h : Phase} (hg : g.Good d)
    (hh : h.Good d) (hgl : g.lexp = f.lexp) (hgc : C₀ d q g = C₀ d q f) (hhl : h.lexp = f.lexp)
    (hhc : C₀ d q h = C₀ d q f) {e c : ℝ} (hgh : h = g + Finsupp.single e c) :
    ∃ η : ℝ, 0 < η ∧ (fun ξ => critVal d q h ξ - critVal d q g ξ +
      c * (q * C₀ d q f) ^ e * ξ ^ (e / (d * f.lexp - 1))) =O[atTop]
        fun ξ => ξ ^ (e / (d * f.lexp - 1) - η) := by
  obtain ⟨ηg, hηg, hOg, -⟩ := zcrit_props hq hd hg
  obtain ⟨ηh, hηh, hOh, -⟩ := zcrit_props hq hd hh
  obtain ⟨-, hzg⟩ := hasExp_zcrit hq hd hg
  obtain ⟨-, hzh⟩ := hasExp_zcrit hq hd hh
  have hd0 : 0 < d := by linarith
  have hC := C₀_pos hq hd0 hf
  set η := min ηg ηh with hη
  have hη0 : 0 < η := lt_min hηg hηh
  have hbg : (fun ξ => (1 + zcrit d q g ξ) ^ e - 1) =O[atTop] fun ξ => ξ ^ (-η) :=
    ((binom_isBigO_one e).comp_tendsto hzg).trans (hOg.trans (rpow_isBigO_rpow (by simp [hη])))
  have hbh : (fun ξ => (1 + zcrit d q h ξ) ^ e - 1) =O[atTop] fun ξ => ξ ^ (-η) :=
    ((binom_isBigO_one e).comp_tendsto hzh).trans (hOh.trans (rpow_isBigO_rpow (by simp [hη])))
  set A := c * (q * C₀ d q f) ^ e with hA
  have hmain := ((hbg.norm_left.add hbh.norm_left).const_mul_left |A|)
  refine ⟨η, hη0, ?_⟩
  have hO : (fun ξ => critVal d q h ξ - critVal d q g ξ + A * ξ ^ (e / (d * f.lexp - 1))) =O[atTop]
      fun ξ => ξ ^ (e / (d * f.lexp - 1)) *
        (|A| * (‖(1 + zcrit d q g ξ) ^ e - 1‖ + ‖(1 + zcrit d q h ξ) ^ e - 1‖)) := by
    refine IsBigO.of_bound 1 ?_
    have hdiff : ∀ u, (h - g).eval u = c * u ^ e := fun u => by
      rw [hgh, add_sub_cancel_left, Phase.eval_single]
    filter_upwards [sandwich hd hq hh hg, uval_eq hq hd hg, uval_eq hq hd hh,
      eventually_gt_atTop 0, (hzg.const_add 1).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1 + 0)),
      (hzh.const_add 1).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1 + 0))]
      with ξ ⟨hlo, hhi⟩ hug huh hξ hpg hph
    rw [hdiff, hug, hgc, hgl] at hlo
    rw [hdiff, huh, hhc, hhl] at hhi
    have hk := rpow_pos_of_pos hξ (1 / (d * f.lexp - 1))
    have hsplit : ∀ z : ℝ, 0 < 1 + z → (q * C₀ d q f * ξ ^ (1 / (d * f.lexp - 1)) * (1 + z)) ^ e =
        (q * C₀ d q f) ^ e * ξ ^ (e / (d * f.lexp - 1)) * (1 + z) ^ e := by
      intro z hz
      rw [Real.mul_rpow (by positivity) hz.le, Real.mul_rpow (mul_pos hq hC).le hk.le,
        ← rpow_mul hξ.le]
      ring_nf
    rw [hsplit _ hpg] at hlo
    rw [hsplit _ hph] at hhi
    set E := ξ ^ (e / (d * f.lexp - 1)) with hE
    have hEpos : 0 < E := rpow_pos_of_pos hξ _
    set ag := (1 + zcrit d q g ξ) ^ e - 1
    set ah := (1 + zcrit d q h ξ) ^ e - 1
    have hlo' : -(A * E * ag) ≤ critVal d q h ξ - critVal d q g ξ + A * E := by
      have : (1 + zcrit d q g ξ) ^ e = ag + 1 := by simp [ag]
      rw [this] at hlo
      rw [hA]
      linarith
    have hhi' : critVal d q h ξ - critVal d q g ξ + A * E ≤ -(A * E * ah) := by
      have : (1 + zcrit d q h ξ) ^ e = ah + 1 := by simp [ah]
      rw [this] at hhi
      rw [hA]
      linarith
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_of_pos hEpos, abs_mul, abs_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ |ag| + |ah|),
      abs_le]
    have p1 := mul_nonneg (mul_nonneg hEpos.le (abs_nonneg A)) (abs_nonneg ah)
    have p2 := mul_nonneg (mul_nonneg hEpos.le (abs_nonneg A)) (abs_nonneg ag)
    have h1 : |A * E * ag| ≤ E * (|A| * (|ag| + |ah|)) := by
      rw [abs_mul, abs_mul, abs_of_pos hEpos]
      linarith
    have h2 : |A * E * ah| ≤ E * (|A| * (|ag| + |ah|)) := by
      rw [abs_mul, abs_mul, abs_of_pos hEpos]
      linarith
    constructor
    · linarith [neg_abs_le (A * E * ag), le_abs_self (A * E * ag)]
    · linarith [neg_abs_le (A * E * ah), le_abs_self (A * E * ah)]
  refine hO.trans ?_
  refine (isBigO_mul_rpow (a := e / (d * f.lexp - 1)) (b := -η)
    (isBigO_refl (fun ξ : ℝ => ξ ^ (e / (d * f.lexp - 1))) atTop) hmain).congr_right
      fun ξ => by congr 1

theorem T_slope (hd : 1 < d) (hq : 0 < q) (hf : f.Good d) (hg : g.Good d) {e : ℝ}
    (he : e < f.lexp) (hfg : ∀ e', e < e' → f e' = g e') :
    Phase.T d q f (e / (d * f.lexp - 1)) - Phase.T d q g (e / (d * f.lexp - 1)) =
      -(q * C₀ d q f) ^ e * (f e - g e) := by
  classical
  have hdk : 1 < d * f.lexp := hf.2.1
  have hk : 0 < d * f.lexp - 1 := by linarith
  by_cases he0 : e ≤ 0
  · have hfe : f e = 0 := by
      by_contra h
      exact absurd (hf.2.2.2 e (Finsupp.mem_support_iff.2 h)) (not_lt.2 he0)
    have hge : g e = 0 := by
      by_contra h
      exact absurd (hg.2.2.2 e (Finsupp.mem_support_iff.2 h)) (not_lt.2 he0)
    have hs : e / (d * f.lexp - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg he0 hk.le
    rw [T_flat_zero hq hd hf hs, T_flat_zero hq hd hg hs, hfe, hge]
    ring
  push Not at he0
  set c := f e - g e with hc
  set g₁ : Phase := g + Finsupp.single e c with hg₁def
  have hg₁pos : ∀ e' ∈ g₁.support, 0 < e' := by
    intro e' he'
    rw [Finsupp.mem_support_iff, hg₁def, Finsupp.add_apply, Finsupp.single_apply] at he'
    by_cases h : e = e'
    · exact h ▸ he0
    · rw [ite_eq_right h, add_zero] at he'
      exact hg.2.2.2 e' (Finsupp.mem_support_iff.2 he')
  have hfg₁ : ∀ e', e < e' → f e' = g₁ e' := fun e' h => by
    rw [hg₁def, Finsupp.add_apply, Finsupp.single_apply, ite_eq_right h.ne, add_zero, hfg e' h]
  have hfe₁ : f e = g₁ e := by
    rw [hg₁def, Finsupp.add_apply, Finsupp.single_eq_same, hc]
    ring
  obtain ⟨hg₁, hlexp₁, hlead₁⟩ := agree_good hf hg₁pos he hfg₁
  obtain ⟨-, hlexpg, hleadg⟩ := agree_good hf hg.2.2.2 he hfg
  obtain ⟨l, hl, hll⟩ : ∃ l : ℝ, l < e ∧ ∀ e', l < e' → f e' = g₁ e' := by
    by_cases hne : (f - g₁).support.Nonempty
    · refine ⟨(f - g₁).support.max' hne, ?_, fun e' he' => ?_⟩
      · have hm := (f - g₁).support.max'_mem hne
        rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero] at hm
        by_contra hcon
        push Not at hcon
        rcases hcon.lt_or_eq with h | h
        · exact hm (hfg₁ _ h)
        · exact hm (h ▸ hfe₁)
      · by_contra hcon
        have : e' ∈ (f - g₁).support := by
          rw [Finsupp.mem_support_iff, Finsupp.sub_apply, sub_ne_zero]
          exact hcon
        exact absurd ((f - g₁).support.le_max' e' this) (not_le.2 he')
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty, sub_eq_zero] at hne
      exact ⟨e - 1, by linarith, fun e' _ => by rw [hne]⟩
  have h1 : Phase.T d q f (e / (d * f.lexp - 1)) = Phase.T d q g₁ (e / (d * f.lexp - 1)) :=
    T_congr hd hq hf hg₁ (lt_trans hl he) hll _ (div_lt_div_of_pos_right hl hk)
  obtain ⟨η, hη, hO⟩ := single_diff_asymp hd hq hf hg hg₁ hlexpg (C₀_congr hlexpg hleadg)
    hlexp₁ (C₀_congr hlexp₁ hlead₁) hg₁def
  set es := e / (d * f.lexp - 1) with hes
  have hes0 : 0 < es := div_pos he0 hk
  set A := c * (q * C₀ d q f) ^ e with hA
  set L := max (es - η) 0 with hL
  have hone : (fun _ : ℝ => (1 : ℝ)) =O[atTop] fun ξ => ξ ^ L :=
    (rpow_isBigO_rpow (le_max_right _ _)).congr_left fun ξ => by simp
  have hT := (T_spec hq hd hg).2
  have hT₁ := (T_spec hq hd hg₁).2
  have hdiff : (fun ξ => (Phase.T d q g₁ - Phase.T d q g + Finsupp.single es A).eval ξ)
      =O[atTop] fun ξ => ξ ^ L := by
    refine (((hT.trans hone).sub (hT₁.trans hone)).add (hO.trans
      (rpow_isBigO_rpow (le_max_left _ _)))).congr (fun ξ => ?_) (fun _ => rfl)
    rw [Phase.eval_add, Phase.eval_sub, Phase.eval_single]
    ring
  have hz := (Phase.T d q g₁ - Phase.T d q g + Finsupp.single es A).coeff_eq_zero_of_isBigO hdiff
    es (max_lt (by linarith) hes0)
  rw [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_eq_same] at hz
  rw [h1, hA] at *
  linarith

end Selberg.GapTwo

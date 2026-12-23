module

public import SelbergOrthogonality.GapTwo.Defs
public import Mathlib.Analysis.Analytic.Binomial

@[expose] public section

noncomputable section
open Real Filter Asymptotics Topology

namespace Selberg.GapTwo

theorem rpow_isBigO_rpow {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] fun x => x ^ b := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (rpow_nonneg (by linarith) _), abs_of_nonneg (rpow_nonneg (by linarith) _)]
  exact rpow_le_rpow_of_exponent_le hx h

theorem isBigO_mul_rpow {f g : ℝ → ℝ} {a b : ℝ} (hf : f =O[atTop] fun x => x ^ a)
    (hg : g =O[atTop] fun x => x ^ b) : (fun x => f x * g x) =O[atTop] fun x => x ^ (a + b) := by
  refine (hf.mul hg).congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [rpow_add hx]

namespace Phase

theorem eval_eq_sum (f : Phase) (x : ℝ) : f.eval x = ∑ e ∈ f.support, f e * x ^ e := rfl

def evalHom (x : ℝ) : Phase →+ ℝ where
  toFun f := f.eval x
  map_zero' := by simp [eval]
  map_add' f g := by
    unfold eval
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

@[simp] theorem eval_zero (x : ℝ) : (0 : Phase).eval x = 0 := (evalHom x).map_zero

theorem eval_add (f g : Phase) (x : ℝ) : (f + g).eval x = f.eval x + g.eval x :=
  (evalHom x).map_add f g

theorem eval_neg (f : Phase) (x : ℝ) : (-f).eval x = -f.eval x := (evalHom x).map_neg f

theorem eval_sub (f g : Phase) (x : ℝ) : (f - g).eval x = f.eval x - g.eval x :=
  (evalHom x).map_sub f g

theorem eval_finsetSum {ι : Type*} (s : Finset ι) (F : ι → Phase) (x : ℝ) :
    (∑ i ∈ s, F i).eval x = ∑ i ∈ s, (F i).eval x := map_sum (evalHom x) F s

@[simp] theorem eval_single (e c x : ℝ) : eval (Finsupp.single e c) x = c * x ^ e := by
  unfold eval
  exact Finsupp.sum_single_index (by simp)

theorem eval_smul (c : ℝ) (f : Phase) (x : ℝ) : (c • f).eval x = c * f.eval x := by
  unfold eval
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def mul (f g : Phase) : Phase :=
  ∑ a ∈ f.support, ∑ b ∈ g.support, Finsupp.single (a + b) (f a * g b)

theorem eval_mul (f g : Phase) {x : ℝ} (hx : 0 < x) :
    (f.mul g).eval x = f.eval x * g.eval x := by
  rw [mul, eval_finsetSum, eval_eq_sum, eval_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_single, rpow_add hx]
  ring

theorem eval_isBigO (f : Phase) {A : ℝ} (h : ∀ e ∈ f.support, e ≤ A) :
    (fun x => f.eval x) =O[atTop] fun x => x ^ A := by
  show (fun x => ∑ e ∈ f.support, f e * x ^ e) =O[atTop] _
  exact IsBigO.fun_sum fun e he => (rpow_isBigO_rpow (h e he)).const_mul_left (f e)

theorem tendsto_eval_of_neg (f : Phase) (h : ∀ e ∈ f.support, e < 0) :
    Tendsto (fun x => f.eval x) atTop (𝓝 0) := by
  show Tendsto (fun x => ∑ e ∈ f.support, f e * x ^ e) atTop _
  rw [show (0 : ℝ) = ∑ e ∈ f.support, f e * 0 by simp]
  refine tendsto_finsetSum _ fun e he => (Tendsto.const_mul _ ?_)
  have := tendsto_rpow_neg_atTop (y := -e) (by linarith [h e he])
  simpa using this

theorem exists_isBigO_neg (f : Phase) (h : ∀ e ∈ f.support, e < 0) :
    ∃ δ : ℝ, 0 < δ ∧ (fun x => f.eval x) =O[atTop] fun x => x ^ (-δ) := by
  by_cases hs : f.support.Nonempty
  · refine ⟨-f.support.max' hs, by linarith [h _ (f.support.max'_mem hs)], ?_⟩
    exact f.eval_isBigO fun e he => by rw [neg_neg]; exact f.support.le_max' e he
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hs
    exact ⟨1, one_pos, by simpa [hs] using isBigO_zero (fun x : ℝ => x ^ (-(1:ℝ))) atTop⟩

theorem coeff_eq_zero_of_isBigO (P : Phase) {L : ℝ}
    (h : (fun x => P.eval x) =O[atTop] fun x => x ^ L) : ∀ e, L < e → P e = 0 := by
  by_contra hne
  push Not at hne
  set s := P.support.filter (L < ·) with hs_def
  have hs : s.Nonempty := by
    obtain ⟨e, he, hPe⟩ := hne
    exact ⟨e, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hPe, he⟩⟩
  set e₀ := s.max' hs
  have he₀ : e₀ ∈ s := s.max'_mem hs
  rw [Finset.mem_filter] at he₀
  have hle : ∀ e ∈ P.support, e ≤ e₀ ∨ e ≤ L := by
    intro e he
    by_cases hLe : L < e
    · exact Or.inl (s.le_max' e (Finset.mem_filter.2 ⟨he, hLe⟩))
    · exact Or.inr (not_lt.1 hLe)
  have hlim : Tendsto (fun x => P.eval x * x ^ (-e₀)) atTop (𝓝 (P e₀)) := by
    have hsum : Tendsto (fun x => ∑ e ∈ P.support, P e * x ^ (e - e₀)) atTop
        (𝓝 (∑ e ∈ P.support, if e = e₀ then P e else 0)) := by
      refine tendsto_finsetSum _ fun e he => ?_
      by_cases hee : e = e₀
      · subst hee
        simp only [sub_self, rpow_zero, mul_one, ite_true]
        exact tendsto_const_nhds
      · rw [ite_eq_right hee]
        have hlt : e < e₀ := by
          rcases hle e he with h1 | h1
          · exact lt_of_le_of_ne h1 hee
          · linarith [he₀.2]
        have := tendsto_rpow_neg_atTop (y := e₀ - e) (by linarith)
        simpa using this.const_mul (P e)
    rw [Finset.sum_ite_eq' P.support e₀, ite_eq_left he₀.1] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [eval_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_assoc, ← rpow_add hx, sub_eq_add_neg]
  have h0 : Tendsto (fun x => P.eval x * x ^ (-e₀)) atTop (𝓝 0) := by
    have hO := isBigO_mul_rpow h (isBigO_refl (fun x : ℝ => x ^ (-e₀)) atTop)
    refine hO.trans_tendsto ?_
    have := tendsto_rpow_neg_atTop (y := e₀ - L) (by linarith [he₀.2])
    simpa [sub_eq_add_neg, add_comm] using this
  exact (Finsupp.mem_support_iff.1 he₀.1) (tendsto_nhds_unique hlim h0)

theorem coeff_of_tendsto (P : Phase) {c : ℝ} (h : Tendsto (fun x => P.eval x) atTop (𝓝 c)) :
    (∀ e, 0 < e → P e = 0) ∧ P 0 = c := by
  have hpos : ∀ e, 0 < e → P e = 0 :=
    P.coeff_eq_zero_of_isBigO ((h.isBigO_one ℝ).trans (by simp [isBigO_refl]))
  refine ⟨hpos, ?_⟩
  set Q : Phase := P.filter (· < 0)
  have hsplit : ∀ x, P.eval x = eval Q x + P 0 * x ^ (0 : ℝ) := by
    intro x
    have : P = Q + Finsupp.single 0 (P 0) := by
      ext e
      simp only [Q, Finsupp.coe_add, Pi.add_apply, Finsupp.filter_apply, Finsupp.single_apply]
      rcases lt_trichotomy e 0 with he | he | he
      · simp [he, Ne.symm he.ne]
      · simp [he]
      · simp [not_lt.2 he.le, Ne.symm he.ne', hpos e he]
    conv_lhs => rw [this]
    rw [eval_add, eval_single]
  have hQ : Tendsto (fun x => eval Q x) atTop (𝓝 0) :=
    tendsto_eval_of_neg Q fun e he => by
      rw [Finsupp.support_filter, Finset.mem_filter] at he
      exact he.2
  have : Tendsto (fun x => P.eval x) atTop (𝓝 (0 + P 0)) := by
    refine (hQ.add tendsto_const_nhds).congr fun x => ?_
    rw [hsplit, rpow_zero, mul_one]
  rw [zero_add] at this
  exact tendsto_nhds_unique this h

end Phase

def HasExp (F : ℝ → ℝ) : Prop :=
  ∀ K : ℝ, ∃ P : Phase, (fun x => F x - P.eval x) =O[atTop] fun x => x ^ (-K)

namespace HasExp

variable {F G : ℝ → ℝ}

theorem congr (hF : HasExp F) (h : F =ᶠ[atTop] G) : HasExp G := by
  intro K
  obtain ⟨P, hP⟩ := hF K
  refine ⟨P, hP.congr' ?_ (Eventually.of_forall fun _ => rfl)⟩
  filter_upwards [h] with x hx
  rw [hx]

theorem eval (P : Phase) : HasExp fun x => P.eval x :=
  fun _ => ⟨P, by simpa using isBigO_zero _ _⟩

theorem const (c : ℝ) : HasExp fun _ => c :=
  (HasExp.eval (Finsupp.single 0 c)).congr (Eventually.of_forall fun x => by simp [Phase.eval_single])

theorem add (hF : HasExp F) (hG : HasExp G) : HasExp fun x => F x + G x := by
  intro K
  obtain ⟨P, hP⟩ := hF K
  obtain ⟨Q, hQ⟩ := hG K
  refine ⟨P + Q, (hP.add hQ).congr (fun x => ?_) (fun _ => rfl)⟩
  rw [Phase.eval_add]
  ring

theorem const_mul (hF : HasExp F) (c : ℝ) : HasExp fun x => c * F x := by
  intro K
  obtain ⟨P, hP⟩ := hF K
  refine ⟨c • P, (hP.const_mul_left c).congr (fun x => ?_) (fun _ => rfl)⟩
  rw [Phase.eval_smul]
  ring

theorem neg (hF : HasExp F) : HasExp fun x => -F x := by
  simpa using hF.const_mul (-1)

theorem sub (hF : HasExp F) (hG : HasExp G) : HasExp fun x => F x - G x := by
  simpa [sub_eq_add_neg] using hF.add hG.neg

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, HasExp (F i)) :
    HasExp fun x => ∑ i ∈ s, F i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasExp.const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isBigO_rpow (hF : HasExp F) : ∃ A : ℝ, 0 ≤ A ∧ F =O[atTop] fun x => x ^ A := by
  obtain ⟨P, hP⟩ := hF 0
  set A := max 0 (if h : P.support.Nonempty then P.support.max' h else 0)
  have hA : ∀ e ∈ P.support, e ≤ A := fun e he =>
    le_max_of_le_right (by rw [dite_eq_left ⟨e, he⟩]; exact P.support.le_max' e he)
  refine ⟨A, le_max_left _ _, ?_⟩
  have h1 := (hP.trans (rpow_isBigO_rpow (show -(0:ℝ) ≤ A by simp [A]))).add (P.eval_isBigO hA)
  simpa using h1

theorem mul (hF : HasExp F) (hG : HasExp G) : HasExp fun x => F x * G x := by
  intro K
  obtain ⟨AF, hAF, hFO⟩ := hF.isBigO_rpow
  obtain ⟨AG, hAG, hGO⟩ := hG.isBigO_rpow
  set K' := max K 0
  have hK1 : K ≤ K' := le_max_left K 0
  have hK2 : 0 ≤ K' := le_max_right K 0
  obtain ⟨P, hP⟩ := hF (K' + AG)
  obtain ⟨Q, hQ⟩ := hG (K' + AF)
  refine ⟨P.mul Q, ?_⟩
  have e1 := (isBigO_mul_rpow hFO hQ).trans (rpow_isBigO_rpow (b := -K) (by linarith))
  have e2 := (isBigO_mul_rpow hP hGO).trans (rpow_isBigO_rpow (b := -K) (by linarith))
  have e3 := (isBigO_mul_rpow hP hQ).trans (rpow_isBigO_rpow (b := -K) (by linarith))
  refine ((e1.add e2).sub e3).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Phase.eval_mul _ _ hx]
  ring

theorem pow (hF : HasExp F) (n : ℕ) : HasExp fun x => F x ^ n := by
  induction n with
  | zero => simpa using HasExp.const 1
  | succ n ih => simpa [pow_succ] using ih.mul hF

theorem mul_rpow (hF : HasExp F) (a : ℝ) : HasExp fun x => F x * x ^ a :=
  (hF.mul (HasExp.eval (Finsupp.single a 1))).congr (Eventually.of_forall fun x => by
    simp [Phase.eval_single])

theorem isBigO_neg_of_tendsto_zero (hF : HasExp F) (h0 : Tendsto F atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ F =O[atTop] fun x => x ^ (-δ) := by
  obtain ⟨P, hP⟩ := hF 1
  have hPlim : Tendsto (fun x => P.eval x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => F x - P.eval x) atTop (𝓝 0) :=
      hP.trans_tendsto (tendsto_rpow_neg_atTop one_pos)
    simpa using h0.sub h1
  obtain ⟨hpos, h00⟩ := P.coeff_of_tendsto hPlim
  have hneg : ∀ e ∈ P.support, e < 0 := by
    intro e he
    rw [Finsupp.mem_support_iff] at he
    by_contra hc
    rcases (not_lt.1 hc).lt_or_eq with hc | hc
    · exact he (hpos e hc)
    · exact he (hc ▸ h00)
  obtain ⟨δ, hδ, hPO⟩ := Phase.exists_isBigO_neg P hneg
  refine ⟨min δ 1, lt_min hδ one_pos, ?_⟩
  have := (hP.trans (rpow_isBigO_rpow (show -(1:ℝ) ≤ -min δ 1 by simp))).add
    (hPO.trans (rpow_isBigO_rpow (show -δ ≤ -min δ 1 by simp)))
  simpa using this

theorem comp (hF : HasExp F) (h0 : Tendsto F atTop (𝓝 0)) {g : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hg : HasFPowerSeriesAt g p 0) :
    HasExp fun x => g (F x) := by
  obtain ⟨δ, hδ, hFδ⟩ := hF.isBigO_neg_of_tendsto_zero h0
  intro K
  obtain ⟨n, hn⟩ := exists_nat_ge (K / δ)
  have h1 := (hg.isBigO_sub_partialSum_pow n).comp_tendsto h0
  have hpoly : HasExp fun x => p.partialSum n (F x) := by
    have : (fun x => p.partialSum n (F x)) =
        fun x => ∑ k ∈ Finset.range n, p.coeff k * F x ^ k := by
      funext x
      simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [this]
    exact HasExp.sum _ fun k _ => (hF.pow k).const_mul _
  obtain ⟨P, hP⟩ := hpoly K
  refine ⟨P, ?_⟩
  have h2 : (fun x => ‖F x‖ ^ n) =O[atTop] fun x => x ^ (-K) := by
    have h3 : (fun x => ‖F x‖ ^ n) =O[atTop] fun x => (x ^ (-δ)) ^ n :=
      (hFδ.norm_left.pow n).congr_right fun _ => rfl
    refine h3.trans ((IsBigO.congr' (rpow_isBigO_rpow (show -δ * n ≤ -K by
      rw [div_le_iff₀ hδ] at hn; nlinarith)) ?_ (Eventually.of_forall fun _ => rfl)))
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← rpow_natCast, ← rpow_mul hx.le]
  have := (h1.trans h2).add hP
  refine this.congr (fun x => ?_) (fun _ => rfl)
  simp only [zero_add, Function.comp]
  ring

end HasExp

theorem binom_isBigO_one (c : ℝ) :
    (fun y : ℝ => (1 + y) ^ c - 1) =O[𝓝 0] fun y => y := by
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := c)).isBigO_sub_partialSum_pow 1
  simp only [FormalMultilinearSeries.partialSum, Finset.range_one, Finset.sum_singleton,
    binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, Ring.choose_zero_right, pow_zero,
    one_smul, zero_add, pow_one] at h
  exact h.trans (isBigO_norm_left.2 (isBigO_refl _ _)) |>.congr_right fun _ => rfl

theorem binom_isBigO_two (c : ℝ) :
    (fun y : ℝ => (1 + y) ^ c - 1 - c * y) =O[𝓝 0] fun y => y ^ 2 := by
  have h := (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := c)).isBigO_sub_partialSum_pow 2
  simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    Ring.choose_zero_right, Ring.choose_one_right, pow_zero, zero_add, pow_one,
    smul_eq_mul, Real.norm_eq_abs, sq_abs] at h
  refine h.congr (fun y => ?_) (fun _ => rfl)
  ring

theorem one_add_rpow_sub_isBigO (c : ℝ) {z P : ℝ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hP : Tendsto P atTop (𝓝 0)) :
    (fun x => (1 + z x) ^ c - (1 + P x) ^ c) =O[atTop] fun x => z x - P x := by
  set u : ℝ → ℝ := fun x => (z x - P x) / (1 + P x) with hu
  have h1P : Tendsto (fun x => 1 + P x) atTop (𝓝 1) := by simpa using hP.const_add 1
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h := (hz.sub hP).div h1P one_ne_zero
    simp only [sub_self, zero_div] at h
    exact h
  have hA := (binom_isBigO_one c).comp_tendsto hu0
  have hB : u =O[atTop] fun x => z x - P x := by
    have hinv : (fun x => (1 + P x)⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
      (h1P.inv₀ one_ne_zero).isBigO_one ℝ
    simpa [hu, div_eq_mul_inv] using (isBigO_refl (fun x => z x - P x) atTop).mul hinv
  have hC : (fun x => (1 + P x) ^ c) =O[atTop] fun _ => (1 : ℝ) := by
    have : Tendsto (fun x => (1 + P x) ^ c) atTop (𝓝 ((1 : ℝ) ^ c)) :=
      h1P.rpow_const (Or.inl one_ne_zero)
    exact this.isBigO_one ℝ
  have hmain := hC.mul (hA.trans hB)
  refine (hmain.congr' ?_ (Eventually.of_forall fun x => by simp)).trans (isBigO_refl _ _)
  filter_upwards [h1P.eventually (lt_mem_nhds one_half_lt_one),
    (hu0.const_add 1).eventually (lt_mem_nhds (by norm_num : (1:ℝ) / 2 < 1 + 0))] with x hx1 hx2
  simp only [Function.comp] at *
  have hpos : 0 < 1 + P x := by linarith
  have hupos : 0 < 1 + u x := by linarith
  have hprod : 1 + z x = (1 + P x) * (1 + u x) := by
    rw [hu]
    field_simp
    ring
  rw [hprod, Real.mul_rpow hpos.le hupos.le]
  ring

theorem H2_sub_isBigO (b : ℝ) {z P : ℝ → ℝ} (hz : Tendsto z atTop (𝓝 0))
    (hP : Tendsto P atTop (𝓝 0)) :
    (fun x => ((1 + z x) ^ b - 1 - b * z x) - ((1 + P x) ^ b - 1 - b * P x)) =O[atTop]
      fun x => (|P x| + |z x - P x|) * (z x - P x) := by
  set u : ℝ → ℝ := fun x => (z x - P x) / (1 + P x) with hu
  have h1P : Tendsto (fun x => 1 + P x) atTop (𝓝 1) := by simpa using hP.const_add 1
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h := (hz.sub hP).div h1P one_ne_zero
    simp only [sub_self, zero_div] at h
    exact h
  have hB : u =O[atTop] fun x => z x - P x := by
    have hinv : (fun x => (1 + P x)⁻¹) =O[atTop] fun _ => (1 : ℝ) :=
      (h1P.inv₀ one_ne_zero).isBigO_one ℝ
    simpa [hu, div_eq_mul_inv] using (isBigO_refl (fun x => z x - P x) atTop).mul hinv
  have hC : (fun x => (1 + P x) ^ b) =O[atTop] fun _ => (1 : ℝ) := by
    have : Tendsto (fun x => (1 + P x) ^ b) atTop (𝓝 ((1 : ℝ) ^ b)) :=
      h1P.rpow_const (Or.inl one_ne_zero)
    exact this.isBigO_one ℝ
  have hT1 : (fun x => (1 + P x) ^ b * ((1 + u x) ^ b - 1 - b * u x)) =O[atTop]
      fun x => (|P x| + |z x - P x|) * (z x - P x) := by
    have h2 := (binom_isBigO_two b).comp_tendsto hu0
    have h3 : (fun x => u x ^ 2) =O[atTop] fun x => (z x - P x) ^ 2 := by
      simpa [pow_two] using hB.mul hB
    refine ((hC.mul (h2.trans h3)).trans ?_).congr' (Eventually.of_forall fun x => by simp)
      (Eventually.of_forall fun _ => rfl)
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp only [one_mul, norm_mul, Real.norm_eq_abs, abs_pow, sq_abs]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ |P x| + |z x - P x|)]
    have := sq_abs (z x - P x)
    nlinarith [abs_nonneg (P x), abs_nonneg (z x - P x)]
  have hT2 : (fun x => b * (z x - P x) * ((1 + P x) ^ (b - 1) - 1)) =O[atTop]
      fun x => (|P x| + |z x - P x|) * (z x - P x) := by
    have h4 : (fun x => (1 + P x) ^ (b - 1) - 1) =O[atTop] P :=
      (binom_isBigO_one (b - 1)).comp_tendsto hP
    have h5 := ((isBigO_refl (fun x => z x - P x) atTop).const_mul_left b).mul h4
    refine h5.trans (IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_))
    simp only [one_mul, norm_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ |P x| + |z x - P x|)]
    nlinarith [abs_nonneg (P x), abs_nonneg (z x - P x)]
  refine (hT1.add hT2).congr' ?_ (Eventually.of_forall fun _ => rfl)
  filter_upwards [h1P.eventually (lt_mem_nhds one_half_lt_one),
    (hu0.const_add 1).eventually (lt_mem_nhds (by norm_num : (1:ℝ) / 2 < 1 + 0))] with x hx1 hx2
  have hpos : 0 < 1 + P x := by linarith
  have hupos : 0 < 1 + u x := by linarith
  have hprod : 1 + z x = (1 + P x) * (1 + u x) := by
    rw [hu]
    field_simp
    ring
  have hpow : (1 + P x) ^ b = (1 + P x) * (1 + P x) ^ (b - 1) := by
    rw [Real.rpow_sub_one hpos.ne']
    field_simp
  rw [hprod, Real.mul_rpow hpos.le hupos.le]
  have hz' : z x = P x + (1 + P x) * u x := by
    rw [hu]
    field_simp
    ring
  rw [hz', hpow]
  ring

theorem HasExp.one_add_rpow {F : ℝ → ℝ} (hF : HasExp F) (h0 : Tendsto F atTop (𝓝 0)) (c : ℝ) :
    HasExp fun x => (1 + F x) ^ c :=
  hF.comp h0 (g := fun y => (1 + y) ^ c) Real.one_add_rpow_hasFPowerSeriesAt_zero

theorem hasExp_of_fixed {ι : Type*} (s : Finset ι) (a ω c : ι → ℝ) (hω : ∀ i ∈ s, 0 < ω i)
    {β : ℝ} (hβ : β ≠ 0) {z : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hz : z =O[atTop] fun x => x ^ (-η))
    (heq : ∀ᶠ x in atTop, (1 + z x) ^ β - 1 = ∑ i ∈ s, a i * x ^ (-ω i) * (1 + z x) ^ c i) :
    HasExp z := by
  obtain ⟨θ, hθ, hθη, hθω⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ η ∧ ∀ i ∈ s, θ ≤ ω i := by
    classical
    by_cases hne : s.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s ω hne
      exact ⟨min η (ω i₀), lt_min hη (hω i₀ hi₀), min_le_left _ _,
        fun i hi => (min_le_right _ _).trans (hmin i hi)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨η, hη, le_rfl, by simp [hne]⟩
  have hz0 : Tendsto z atTop (𝓝 0) := hz.trans_tendsto (tendsto_rpow_neg_atTop hη)
  have key : ∀ n : ℕ, ∃ P : Phase,
      (fun x => z x - P.eval x) =O[atTop] fun x => x ^ (-(η + n * θ)) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simpa using hz⟩
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      set K := η + n * θ with hKdef
      have hK : η ≤ K := by
        have : 0 ≤ (n : ℝ) * θ := by positivity
        linarith
      have hPO : (fun x => P.eval x) =O[atTop] fun x => x ^ (-η) := by
        have h1 := hP.trans (rpow_isBigO_rpow (show -K ≤ -η by linarith))
        simpa using hz.sub h1
      have hP0 : Tendsto (fun x => P.eval x) atTop (𝓝 0) :=
        hPO.trans_tendsto (tendsto_rpow_neg_atTop hη)
      set W : ℝ → ℝ := fun x => (∑ i ∈ s, a i * x ^ (-ω i) * (1 + P.eval x) ^ c i -
        ((1 + P.eval x) ^ β - 1 - β * P.eval x)) / β with hWdef
      have hPexp : HasExp fun x => P.eval x := HasExp.eval P
      have hW : HasExp W := by
        have h1 : HasExp fun x => ∑ i ∈ s, a i * x ^ (-ω i) * (1 + P.eval x) ^ c i := by
          refine HasExp.sum s fun i _ => ?_
          refine (((hPexp.one_add_rpow hP0 (c i)).mul_rpow (-ω i)).const_mul (a i)).congr
            (Eventually.of_forall fun x => ?_)
          ring
        have h2 : HasExp fun x => (1 + P.eval x) ^ β - 1 - β * P.eval x :=
          ((hPexp.one_add_rpow hP0 β).sub (HasExp.const 1)).sub (hPexp.const_mul β)
        refine ((h1.sub h2).const_mul β⁻¹).congr (Eventually.of_forall fun x => ?_)
        simp only [hWdef]
        rw [div_eq_inv_mul]
      have hzW : (fun x => z x - W x) =O[atTop] fun x => x ^ (-(K + θ)) := by
        have hdiff : (fun x => z x - P.eval x) =O[atTop] fun x => x ^ (-K) := hP
        have hT1 : (fun x => ∑ i ∈ s, a i * x ^ (-ω i) * ((1 + z x) ^ c i - (1 + P.eval x) ^ c i))
            =O[atTop] fun x => x ^ (-(K + θ)) := by
          refine IsBigO.fun_sum fun i hi => ?_
          have h1 := (one_add_rpow_sub_isBigO (c i) hz0 hP0).trans hdiff
          have h2 : (fun x : ℝ => a i * x ^ (-ω i)) =O[atTop] fun x => x ^ (-θ) :=
            (rpow_isBigO_rpow (by linarith [hθω i hi])).const_mul_left (a i)
          refine (isBigO_mul_rpow h2 h1).congr (fun x => by ring) (fun x => by ring_nf)
        have hT2 : (fun x => ((1 + z x) ^ β - 1 - β * z x) -
            ((1 + P.eval x) ^ β - 1 - β * P.eval x)) =O[atTop] fun x => x ^ (-(K + θ)) := by
          have h1 := H2_sub_isBigO β hz0 hP0
          have h2 : (fun x => |P.eval x| + |z x - P.eval x|) =O[atTop] fun x => x ^ (-θ) := by
            refine (hPO.abs_left.add (hdiff.abs_left.trans
              (rpow_isBigO_rpow (show -K ≤ -η by linarith)))).trans ?_
            simpa using rpow_isBigO_rpow (show -η ≤ -θ by linarith)
          refine h1.trans ((isBigO_mul_rpow h2 hdiff).congr (fun _ => rfl) (fun x => by ring_nf))
        refine ((hT1.sub hT2).const_mul_left β⁻¹).congr' ?_ (Eventually.of_forall fun _ => rfl)
        filter_upwards [heq] with x hx
        simp only [hWdef]
        field_simp
        simp only [mul_sub, Finset.sum_sub_distrib]
        linear_combination (-1 : ℝ) * hx
      obtain ⟨Q, hQ⟩ := hW (K + θ)
      refine ⟨Q, ?_⟩
      have := hzW.add hQ
      refine this.congr (fun x => by ring) (fun x => ?_)
      congr 1
      push_cast
      ring
  intro K
  obtain ⟨n, hn⟩ := exists_nat_ge ((K - η) / θ)
  obtain ⟨P, hP⟩ := key n
  refine ⟨P, hP.trans (rpow_isBigO_rpow ?_)⟩
  rw [div_le_iff₀ hθ] at hn
  linarith

end Selberg.GapTwo

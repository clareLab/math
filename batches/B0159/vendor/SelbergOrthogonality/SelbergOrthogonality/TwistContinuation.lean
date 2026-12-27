module

public import SelbergDefinitions.TwistContinuation
public import SelbergOrthogonality.Reflection
public import SelbergOrthogonality.TwistThetaTests
public import SelbergOrthogonality.TwistGammaKernels
public import SelbergOrthogonality.TwistKernelDecay

@[expose] public section

noncomputable section
open Finset Real Set MeasureTheory
open scoped Classical ComplexConjugate

namespace Selberg

private theorem twist_growth_const (a : ℂ) : QuadraticGrowth (fun _ => a) := by
  refine ⟨1+‖a‖, by positivity, fun z => ?_⟩
  have h : (1:ℝ) ≤ (1+‖z‖)^2 := by nlinarith [norm_nonneg z]
  exact (by linarith [Real.add_one_le_exp ‖a‖] : ‖a‖ ≤ exp ‖a‖).trans
    (exp_le_exp.mpr (by nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr h)]))

private theorem twist_growth_translate {f : ℂ → ℂ} (h : QuadraticGrowth f) (a : ℂ) :
    QuadraticGrowth (fun z => f (z+a)) := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C*(1+‖a‖)^2, by positivity, fun z => (hf _).trans ?_⟩
  apply exp_le_exp.mpr
  rw [mul_assoc, ← mul_pow]
  have he : 1 + ‖z+a‖ ≤ (1+‖a‖)*(1+‖z‖) := by
    nlinarith [norm_add_le z a, mul_nonneg (norm_nonneg a) (norm_nonneg z)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hC.le

private theorem twist_growth_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, QuadraticGrowth (f i)) : QuadraticGrowth (fun z => ∏ i ∈ S, f i z) := by
  induction S using Finset.induction_on with
  | empty =>
      convert twist_growth_const 1 using 1
      funext z
      exact Finset.prod_empty
  | insert i S hi ih =>
      simp only [prod_insert hi]
      exact (hf i (mem_insert_self ..)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem Archimedean.reciprocal_growth (A : Archimedean) : QuadraticGrowth A.reciprocal := by
  unfold reciprocal
  refine (cpow_neg_growth A.hQ).mul (twist_growth_prod univ _ (fun i _ => ?_))
  exact (twist_growth_translate reciprocal_gamma_growth (A.shift i)).scale (A.weight i:ℂ)

theorem twistFinitePart_continuation {a : Coeff} {A : Archimedean} {C : ℝ} (hC : 0 < C)
    {F : ℂ → ℂ} (hFd : Differentiable ℂ F) (hFg : QuadraticGrowth F)
    (hseries : ∀ s : ℂ, 1 < s.re →
      HasSum (fun n : ℕ => LSeries.term a s n * ((C:ℂ)*A.factor s)) (F s))
    (hreflect : ∀ s : ℂ, F s = A.root * conj (F (1-conj s))) :
    Continuation a A 0 (twistFinitePart A C F) := by
  have hC₀ : (C:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC.ne'
  have hF (s : ℂ) (hs : 0 < s.re) :
      A.factor s * twistFinitePart A C F s = (C:ℂ)⁻¹ * F s := by
    rw [twistFinitePart, A.reciprocal_eq]
    field_simp [A.factor_ne hs]
  refine ⟨((hFd.const_mul _).mul A.reciprocal_differentiable),
    (((twist_growth_const _).mul hFg).mul A.reciprocal_growth).finiteOrder, ?_, ?_⟩
  · intro s hs
    rw [pow_zero, div_one]
    refine (((hseries s hs).mul_left ((C:ℂ)⁻¹)).mul_right (A.reciprocal s)).congr_fun (fun n => ?_)
    rw [A.reciprocal_eq]
    field_simp [hC₀, A.factor_ne (zero_lt_one.trans hs)]
  · intro s hs hs'
    have hsr : 0 < (1-conj s).re := by simpa using sub_pos.mpr hs'
    rw [pow_zero, div_one, pow_zero, div_one, hF s hs, hF _ hsr, map_mul, map_inv₀,
      Complex.conj_ofReal, hreflect s]
    ring

private theorem twist_integral_norm_scaled {g : ℝ → ℝ} (hg : ∀ x > 0, 0 ≤ g x)
    {b : ℝ} (hb : 0 < b) (c s : ℂ) :
    (∫ x in Ioi (0:ℝ), ‖(x:ℂ)^(s-1) * (c * (g (b*x):ℂ))‖) =
      (‖c‖ * b^(-s.re)) * (mellin (fun x => (g x:ℂ)) (s.re:ℂ)).re := by
  have he : (mellin (fun x => (g (b*x):ℂ)) (s.re:ℂ)).re =
      ∫ x in Ioi (0:ℝ), x^(s.re-1) * g (b*x) := by
    suffices h : mellin (fun x => (g (b*x):ℂ)) (s.re:ℂ) =
        ((∫ x in Ioi (0:ℝ), x^(s.re-1) * g (b*x) : ℝ):ℂ) by rw [h, Complex.ofReal_re]
    rw [mellin, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change (x:ℂ)^((s.re:ℂ)-1) • (g (b*x):ℂ) = ((x^(s.re-1)*g (b*x) : ℝ):ℂ)
    rw [smul_eq_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow (mem_Ioi.mp hx).le, ← Complex.ofReal_mul]
  calc
    _ = ‖c‖ * (∫ x in Ioi (0:ℝ), x^(s.re-1) * g (b*x)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      change ‖(x:ℂ)^(s-1)*(c*(g (b*x):ℂ))‖ = ‖c‖*(x^(s.re-1)*g (b*x))
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re,
        Complex.norm_real, Real.norm_of_nonneg (hg (b*x) (mul_pos hb hx))]
      ring
    _ = _ := by
      rw [← he, mellin_comp_mul_left (fun t => (g t:ℂ)) _ hb, smul_eq_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow hb.le, Complex.re_ofReal_mul]
      ring

theorem theta_hasSum_mellin {a : Coeff} (ha : Ramanujan a) {g : ℝ → ℝ}
    (hg0 : ∀ x > 0, 0 ≤ g x) {D : ℝ} (hD : 0 < D) {s G : ℂ} (hs : 1 < s.re)
    (hG : HasMellin (fun x => (g x : ℂ)) s G) :
    HasSum (fun n : ℕ => LSeries.term a s n * ((D:ℂ)^s * G)) (mellin (twistTheta a g D) s) := by
  let F (n : ℕ) (x : ℝ) := (x:ℂ)^(s-1) * (a n * (g ((n:ℝ)*x/D):ℂ))
  have hscale (n : ℕ) (x : ℝ) : (n:ℝ)*x/D = ((n:ℝ)/D)*x := by ring
  have hInt (n : ℕ) : IntegrableOn (F n) (Ioi (0:ℝ)) := by
    by_cases hn : n = 0
    · subst n; simp [F]
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h := (MellinConvergent.comp_mul_left (div_pos hn₀ hD)).mpr hG.1
    have hi := h.const_smul (a n)
    simpa only [MellinConvergent, smul_eq_mul, F, hscale, mul_left_comm] using hi
  have hnorm (n : ℕ) : (∫ x in Ioi (0:ℝ), ‖F n x‖) =
      (‖a n‖/(n:ℝ)^s.re) * (D^s.re * (mellin (fun x => (g x:ℂ)) (s.re:ℂ)).re) := by
    by_cases hn : n=0
    · subst n; simp [F]
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp_rw [F, hscale]
    rw [twist_integral_norm_scaled hg0 (div_pos hn₀ hD),
      div_rpow hn₀.le hD.le, rpow_neg hn₀.le, rpow_neg hD.le, div_inv_eq_mul, div_eq_mul_inv]
    ring
  have hswap := hasSum_integral_of_summable_integral_norm hInt
    ((ha.absSum hs).mul_right _ |>.congr (fun n => (hnorm n).symm))
  have hval (n : ℕ) : (∫ x in Ioi (0:ℝ), F n x) =
      LSeries.term a s n * ((D:ℂ)^s * G) := by
    by_cases hn : n=0
    · subst n; simp [F]
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h : (∫ x in Ioi (0:ℝ), F n x) = a n * mellin (fun x => (g (((n:ℝ)/D)*x):ℂ)) s := by
      rw [mellin, ← integral_const_mul]
      simp only [F, hscale, smul_eq_mul, mul_left_comm]
    rw [h, mellin_comp_mul_left (fun t => (g t:ℂ)) _ (div_pos hn₀ hD), hG.2, smul_eq_mul, Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg hn₀.le hD.le, Complex.cpow_neg, Complex.cpow_neg, div_inv_eq_mul,
      Complex.ofReal_natCast, LSeries.term_of_ne_zero hn, div_eq_mul_inv]
    ring
  have hval' : (∫ x in Ioi (0:ℝ), ∑' n, F n x) = mellin (twistTheta a g D) s := by
    unfold mellin twistTheta
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change (∑' n, (x:ℂ)^(s-1) * (a n * (g ((n:ℝ)*x/D):ℂ))) =
      (x:ℂ)^(s-1) * (∑' n, a n * (g ((n:ℝ)*x/D):ℂ))
    exact tsum_mul_left
  rw [hval'] at hswap
  exact hswap.congr_fun fun n => (hval n).symm

theorem twistTheta_hasSum_mellin {a : Coeff} (ha : Ramanujan a) {d : ℕ} (hd : 2 ≤ d)
    (L e : ℕ) {D : ℝ} (hD : 0 < D)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => LSeries.term a s n * ((D:ℂ)^s * twistGamma d L e s))
      (mellin (twistTheta a (twistGammaProfile d L e) D) s) :=
  theta_hasSum_mellin ha (fun _ hx => twistGammaProfile_nonneg d L e hx) hD hs
    (twistGammaProfile_hasMellin hd L e (zero_lt_one.trans hs))

theorem twistTheta_data {a : Coeff} (ha : Ramanujan a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Ioi 0)) {D k b C : ℝ} (hD : 0 < D) (hk : 0 < k)
    (hb : 0 < b) (hC : 0 ≤ C) (hgb : ∀ x > 0, ‖g x‖ ≤ C*exp (-b*x^k⁻¹)) :
    ContinuousOn (twistTheta a g D) (Ioi 0) ∧
      ExpDecay (fun t : ℝ => twistTheta a g D (t^k)) ∧
      (∀ y > 0, Summable (fun n : ℕ => a n * (g ((n:ℝ)*y/D) : ℂ))) := by
  let q := b*D^(-k⁻¹)
  have hq : 0 < q := mul_pos hb (rpow_pos_of_pos hD _)
  let F (n : ℕ) (t : ℝ) := a n * (g ((n:ℝ)*t^k/D) : ℂ)
  let G (t : ℝ) := twistTheta a g D (t^k)
  have hF (n : ℕ) {t : ℝ} (ht : 0 < t) : ‖F n t‖ ≤ C*(‖a n‖*exp (-freq k q n*t)) := by
    by_cases hn : n=0
    · subst n; simp [F]
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hx : 0 < (n:ℝ)*t^k/D := by positivity
    have he : ((n:ℝ)*t^k/D)^k⁻¹ = (n:ℝ)^k⁻¹*t*D^(-k⁻¹) := by
      rw [div_rpow (by positivity) hD.le, mul_rpow hn₀.le (by positivity), ← rpow_mul ht.le,
        mul_inv_cancel₀ hk.ne', rpow_one, rpow_neg hD.le, div_eq_mul_inv]
    dsimp only [F]
    rw [norm_mul, Complex.norm_real]
    refine (mul_le_mul_of_nonneg_left (hgb _ hx) (norm_nonneg _)).trans_eq ?_
    rw [he, freq]
    unfold q
    rw [show -b*((n:ℝ)^k⁻¹*t*D^(-k⁻¹)) = -(b*D^(-k⁻¹)*(n:ℝ)^k⁻¹)*t by ring]
    ring
  have hsum {t : ℝ} (ht : 0 < t) : Summable (fun n : ℕ => F n t) :=
    ((theta_majorant ha hk hq ht).mul_left C).of_norm_bounded (fun n => hF n ht)
  have hFc (n : ℕ) : ContinuousOn (F n) (Ioi 0) := by
    by_cases hn : n = 0
    · subst n; simpa [F] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℂ)) (Ioi 0))
    have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    apply continuousOn_const.mul
    apply Complex.continuous_ofReal.comp_continuousOn
    refine hg.comp ((continuousOn_const.mul ?_).div_const D) (fun t ht => ?_)
    · exact continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt hx))
    · exact div_pos (mul_pos hn₀ (rpow_pos_of_pos ht _)) hD
  have hGc : ContinuousOn G (Ioi 0) := by
    intro t ht
    have ht' : 0 < t/2 := half_pos ht
    suffices hh : ContinuousOn G (Ioi (t/2)) from
      (hh.continuousAt (Ioi_mem_nhds (half_lt_self ht))).continuousWithinAt
    apply continuousOn_tsum (f := F) (fun n => (hFc n).mono (Ioi_subset_Ioi ht'.le))
      ((theta_majorant ha hk hq ht').mul_left C)
    intro n y hy
    refine (hF n (ht'.trans hy)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (mem_Ioi.mp hy).le (neg_nonpos.mpr (by unfold freq; positivity)))
  have htG (y : ℝ) (hy : 0 < y) : G (y^k⁻¹) = twistTheta a g D y := by
    unfold G
    rw [← rpow_mul hy.le, inv_mul_cancel₀ hk.ne', rpow_one]
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · have hm : MapsTo (fun y : ℝ => y^k⁻¹) (Ioi 0) (Ioi 0) := fun _ hy => rpow_pos_of_pos hy _
    exact (hGc.comp (continuousOn_id.rpow_const (fun _ hy => Or.inl (ne_of_gt hy))) hm).congr
      (fun y hy => (htG y hy).symm)
  · let u (n : ℕ) := C*(‖a n‖ * exp (-freq k q n*(1/2)))
    have hu := (theta_majorant ha hk hq (t := 1/2) (by norm_num)).mul_left C
    refine ⟨q/2, ∑' n, u n, half_pos hq, tsum_nonneg (fun _ => by unfold u; positivity), fun t ht => ?_⟩
    change ‖∑' n, F n t‖ ≤ _
    refine tsum_of_norm_bounded (hu.hasSum.mul_right _) (fun n => ?_)
    by_cases hn : n=0
    · subst n; simp [F]
    have hqn := freq_lower hk hq hn
    refine (hF n (zero_lt_one.trans_le ht)).trans ?_
    rw [mul_assoc C, mul_assoc ‖a n‖, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr hqn) (show 0 ≤ t by linarith)])
  · have h := hsum (t := y^k⁻¹) (rpow_pos_of_pos hy _)
    simpa only [F, ← rpow_mul hy.le, inv_mul_cancel₀ hk.ne', rpow_one] using h

end Selberg

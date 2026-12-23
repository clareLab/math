module

public import SelbergDefinitions.Reflection.TwData
public import SelbergOrthogonality.Reflection.Strip
public import SelbergOrthogonality.Reflection.Line
public import SelbergOrthogonality.TwistPrimitive.DigammaLower

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace Selberg.Reflection

lemma re_digamma_lower {a X : ℝ} (ha : 0 < a) :
    ∃ C, ∀ w : ℂ, a ≤ w.re → w.re ≤ X → Real.log (2 + |w.im|) - C ≤ (Complex.digamma w).re := by
  set K : Set ℂ := Icc a X ×ℂ Icc (-(2 * |X| + 6)) (2 * |X| + 6)
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Complex.differentiableAt_Gamma z (fun m h => by
      have : (0 : ℝ) < z.re := hz
      rw [h] at this
      simp at this
      linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])).differentiableWithinAt
  have hcont : ContinuousOn (fun w => (Complex.digamma w).re) K := by
    intro w hw
    have hw' : 0 < w.re := by have := (mem_reProdIm.1 hw).1.1; linarith
    have hA := hd.analyticOnNhd hU w hw'
    have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw'
    have e : (fun w => (Complex.digamma w).re) =
        fun w => (deriv Complex.Gamma w / Complex.Gamma w).re := by
      funext z; rw [Complex.digamma_def, logDeriv_apply]
    rw [e]
    exact (Complex.continuous_re.continuousAt.comp
      (hA.deriv.continuousAt.div hA.continuousAt hG)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  set C1 := Real.log 2 + 2 + Real.eulerMascheroniConstant
  set C2 := |M| + Real.log (2 * |X| + 8)
  refine ⟨max C1 C2, fun w h1 h2 => ?_⟩
  have hX : X ≤ |X| := le_abs_self X
  by_cases hy : 2 * |X| + 6 ≤ |w.im|
  · have h3 := Selberg.Explicit.re_digamma_ge (z := w) (X := |X|) (by linarith) (by linarith) (by linarith)
    have hlog : Real.log (2 + |w.im|) - Real.log 2 ≤ Real.log (|w.im| - |X| - 1) := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) (by linarith)
    linarith [le_max_left C1 C2]
  · push Not at hy
    have hm : w ∈ K := mem_reProdIm.2 ⟨⟨h1, h2⟩, abs_le.1 hy.le⟩
    have h3 := hM w hm
    rw [Real.norm_eq_abs] at h3
    have h4 := neg_abs_le (Complex.digamma w).re
    have hlog : Real.log (2 + |w.im|) ≤ Real.log (2 * |X| + 8) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [le_max_right C1 C2, le_abs_self M]

section Gf

variable {D u : ℝ} {n : ℕ} {β : Fin n → ℝ} {Q : ℝ}

lemma gam_re (hD : 0 < D) (hu : 0 ≤ u) {s : ℂ} (hs : 0 < s.re) : 0 < ((D : ℂ) * s + u).re := by
  simp only [add_re, re_ofReal_mul, ofReal_re]
  positivity

lemma gam_ne (hD : 0 < D) (hu : 0 ≤ u) {s : ℂ} (hs : 0 < s.re) :
    ∀ m : ℕ, (D : ℂ) * s + u ≠ -m := by
  intro m h
  have := gam_re hD hu hs
  rw [h] at this
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma lin_ne (hβ : ∀ j, 0 < β j) {s : ℂ} (hs : 0 < s.re) (j : Fin n) : s + (β j : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [add_re, ofReal_re, zero_re] at this
  linarith [hβ j]

lemma cQ_pos (hQ : 0 < Q) : 0 < Q * Real.pi ^ (-D) := mul_pos hQ (Real.rpow_pos_of_pos Real.pi_pos _)

lemma cQ_ne (hQ : 0 < Q) : ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (cQ_pos (D := D) hQ).ne'

lemma Gf_ne (hD : 0 < D) (hu : 0 ≤ u) (hβ : ∀ j, 0 < β j) (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) :
    Gf D u β Q s ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (fun h => cQ_ne hQ ((cpow_eq_zero_iff _ _).1 h).1)
    (Complex.Gamma_ne_zero_of_re_pos (gam_re hD hu hs))) ?_
  exact Finset.prod_ne_zero_iff.2 fun j _ => lin_ne hβ hs j

lemma Gf_diff (hD : 0 < D) (hu : 0 ≤ u) (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Gf D u β Q) s := by
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl (cQ_ne hQ))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (D * s + u)) s :=
    (Complex.differentiableAt_Gamma _ (gam_ne hD hu hs)).comp s
      ((differentiableAt_id.const_mul _).add_const _)
  have h3 : DifferentiableAt ℂ (fun s : ℂ => ∏ j, (s + (β j : ℂ))) s := by fun_prop
  exact (h1.mul h2).mul h3

lemma Gf_logDeriv (hD : 0 < D) (hu : 0 ≤ u) (hβ : ∀ j, 0 < β j) (hQ : 0 < Q) {s : ℂ}
    (hs : 0 < s.re) :
    deriv (Gf D u β Q) s / Gf D u β Q s =
      (Real.log (Q * Real.pi ^ (-D)) : ℂ) + D * Complex.digamma (D * s + u) +
        ∑ j, (s + β j)⁻¹ := by
  have hc := cQ_ne (D := D) hQ
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl hc)
  have hg : DifferentiableAt ℂ (fun s : ℂ => (D : ℂ) * s + u) s :=
    (differentiableAt_id.const_mul _).add_const _
  have hΓ : DifferentiableAt ℂ Complex.Gamma ((D : ℂ) * s + u) :=
    Complex.differentiableAt_Gamma _ (gam_ne hD hu hs)
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (D * s + u)) s := hΓ.comp s hg
  have h3 : DifferentiableAt ℂ (fun s : ℂ => ∏ j, (s + (β j : ℂ))) s := by fun_prop
  have n1 : ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s ≠ 0 := fun h => hc ((cpow_eq_zero_iff _ _).1 h).1
  have n2 : Complex.Gamma (D * s + u) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (gam_re hD hu hs)
  have n3 : ∏ j, (s + (β j : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => lin_ne hβ hs j
  rw [← logDeriv_apply]
  change logDeriv (fun s => ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s * Complex.Gamma (D * s + u) *
    ∏ j, (s + (β j : ℂ))) s = _
  rw [logDeriv_fun_mul (f := fun s : ℂ => ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s * Complex.Gamma (D * s + u))
    (g := fun s : ℂ => ∏ j, (s + (β j : ℂ))) s (mul_ne_zero n1 n2) n3 (h1.mul h2) h3,
    logDeriv_fun_mul (f := fun s : ℂ => ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s)
    (g := fun s : ℂ => Complex.Gamma (D * s + u)) s n1 n2 h1 h2]
  have e1 : logDeriv (fun s : ℂ => ((Q * Real.pi ^ (-D) : ℝ) : ℂ) ^ s) s =
      (Real.log (Q * Real.pi ^ (-D)) : ℂ) := by
    rw [logDeriv_apply, ((hasDerivAt_id' (x := s)).const_cpow (Or.inl hc)).deriv,
      ofReal_log (cQ_pos hQ).le]
    field_simp
  have e2 : logDeriv (fun s : ℂ => Complex.Gamma (D * s + u)) s = D * Complex.digamma (D * s + u) := by
    have := logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => (D : ℂ) * s + u) hΓ hg
    rw [show (fun s : ℂ => Complex.Gamma (D * s + u)) = Complex.Gamma ∘ fun s : ℂ => (D : ℂ) * s + u
      from rfl, this, ((((hasDerivAt_id' (x := s)).const_mul (D : ℂ)).add_const (u : ℂ))).deriv,
      Complex.digamma_def]
    ring
  have e3 : logDeriv (fun s : ℂ => ∏ j, (s + (β j : ℂ))) s = ∑ j, (s + β j)⁻¹ := by
    rw [logDeriv_fun_prod (fun j _ => lin_ne hβ hs j) (fun j _ => by fun_prop)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [logDeriv_apply, ((hasDerivAt_id' (x := s)).add_const (β j : ℂ)).deriv, one_div]
  rw [e1, e2, e3]

lemma Gf_re (hD : 0 < D) (hu : 0 ≤ u) (hβ : ∀ j, 0 < β j) (hQ : 0 < Q) {s : ℂ} (hs : 0 < s.re) :
    Real.log Q - D * Real.log Real.pi + D * (Complex.digamma (D * s + u)).re ≤
      (deriv (Gf D u β Q) s / Gf D u β Q s).re := by
  rw [Gf_logDeriv hD hu hβ hQ hs, add_re, add_re, ofReal_re, re_ofReal_mul, re_sum,
    Real.log_mul hQ.ne' (Real.rpow_pos_of_pos Real.pi_pos _).ne', Real.log_rpow Real.pi_pos]
  have : 0 ≤ ∑ j, ((s + (β j : ℂ))⁻¹).re := Finset.sum_nonneg fun j _ => by
    rw [inv_re]
    refine div_nonneg ?_ (normSq_nonneg _)
    simp only [add_re, ofReal_re]
    linarith [hβ j]
  linarith

lemma Gf_lower (hD : 1 ≤ D) (hu : 0 ≤ u) (hβ : ∀ j, 0 < β j) :
    ∃ C', ∀ Q : ℝ, 0 < Q → ∀ x t : ℝ, |x| ≤ 1 / 4 →
      Real.log Q + D * Real.log (2 + |t|) - C' ≤
        (deriv (Gf D u β Q) (1 / 2 + pt x t) / Gf D u β Q (1 / 2 + pt x t)).re := by
  obtain ⟨C1, hC1⟩ := re_digamma_lower (a := D / 4) (X := D + u) (by linarith)
  refine ⟨D * Real.log Real.pi + D * C1, fun Q hQ x t hx => ?_⟩
  have hx' := abs_le.1 hx
  have hs : 0 < (1 / 2 + pt x t).re := by simp; linarith
  have h1 := Gf_re (D := D) (u := u) (β := β) (by linarith) hu hβ hQ hs
  have hw1 : D / 4 ≤ ((D : ℂ) * (1 / 2 + pt x t) + u).re := by
    simp only [add_re, re_ofReal_mul, ofReal_re, pt_re]
    norm_num
    nlinarith
  have hw2 : ((D : ℂ) * (1 / 2 + pt x t) + u).re ≤ D + u := by
    simp only [add_re, re_ofReal_mul, ofReal_re, pt_re]
    norm_num
    nlinarith
  have h2 := hC1 _ hw1 hw2
  have him : ((D : ℂ) * (1 / 2 + pt x t) + u).im = D * t := by simp
  rw [him, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < D)] at h2
  have h3 : Real.log (2 + |t|) ≤ Real.log (2 + D * |t|) :=
    Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
  have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ D)
  have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ D)
  nlinarith

lemma Gf_conj (hQ : 0 < Q) (s : ℂ) : conj (Gf D u β Q (conj s)) = Gf D u β Q s := by
  have hc : ((Q * Real.pi ^ (-D) : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg (cQ_pos hQ).le]; exact Real.pi_ne_zero.symm
  have e : (D : ℂ) * conj s + u = conj ((D : ℂ) * s + u) := by simp
  unfold Gf
  rw [map_mul, map_mul, cpow_conj _ _ hc, conj_conj, conj_ofReal, e, Complex.Gamma_conj, conj_conj,
    map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

lemma Gf_line_cont (hD : 0 < D) (hu : 0 ≤ u) (hQ : 0 < Q) {x : ℝ} (hx : |x| ≤ 1 / 4) :
    Continuous (fun t : ℝ => Gf D u β Q (1 / 2 + pt x t)) := by
  have hp : Continuous (fun t : ℝ => 1 / 2 + pt x t) := by unfold pt; fun_prop
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hs : 0 < (1 / 2 + pt x t).re := by have := (abs_le.1 hx).1; simp; linarith
  exact (Gf_diff (D := D) (u := u) (β := β) hD hu hQ hs).continuousAt.comp (f := fun t : ℝ => 1 / 2 + pt x t)
    hp.continuousAt

lemma Gf_ratio (hD : 1 ≤ D) (hu : 0 ≤ u) (hβ : ∀ j, 0 < β j) (hQ : 0 < Q) {C' : ℝ}
    (hC' : ∀ x t : ℝ, |x| ≤ 1 / 4 → Real.log Q + D * Real.log (2 + |t|) - C' ≤
      (deriv (Gf D u β Q) (1 / 2 + pt x t) / Gf D u β Q (1 / 2 + pt x t)).re)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (t : ℝ) :
    ‖Gf D u β Q (1 / 2 + pt (-θ) t)‖ ≤
      Real.exp (-(2 * θ * (Real.log Q + D * Real.log (2 + |t|) - C'))) *
        ‖Gf D u β Q (1 / 2 + pt θ t)‖ := by
  set K := Real.log Q + D * Real.log (2 + |t|) - C'
  have hpos : ∀ v : ℝ, |v| ≤ 1 / 4 → 0 < (1 / 2 + pt v t).re := fun v hv => by
    have := (abs_le.1 hv).1; simp; linarith
  have habs : ∀ v ∈ Icc (-θ) θ, |v| ≤ 1 / 4 := fun v hv =>
    abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hpath : ∀ v : ℝ, HasDerivAt (fun v : ℝ => 1 / 2 + pt v t) 1 v := by
    intro v
    have : (fun v : ℝ => 1 / 2 + pt v t) = fun v : ℝ => (v : ℂ) + (1 / 2 + t * I) := by
      funext v; simp only [pt]; ring
    rw [this]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).add_const (1 / 2 + (t : ℂ) * I)
  have hG := fun v (hv : v ∈ Icc (-θ) θ) =>
    (Gf_diff (D := D) (u := u) (β := β) (by linarith) hu hQ (hpos v (habs v hv))).hasDerivAt.comp v
      (hpath v)
  have hmono : MonotoneOn (fun v => Real.log ‖Gf D u β Q (1 / 2 + pt v t)‖ - K * v)
      (Icc (-θ) θ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun v => (deriv (Gf D u β Q) (1 / 2 + pt v t) / Gf D u β Q (1 / 2 + pt v t)).re - K)
    · intro v hv
      have hne := Gf_ne (D := D) (u := u) (β := β) (by linarith) hu hβ hQ (hpos v (habs v hv))
      refine ContinuousAt.continuousWithinAt
        (ContinuousAt.sub ?_ (continuousAt_const.mul continuousAt_id))
      exact ((hG v hv).continuousAt.norm).log (norm_ne_zero_iff.mpr hne)
    · intro v hv
      rw [interior_Icc] at hv
      have hv' := Ioo_subset_Icc_self hv
      have hne := Gf_ne (D := D) (u := u) (β := β) (by linarith) hu hβ hQ (hpos v (habs v hv'))
      have := (hasDerivAt_log_norm (hG v hv') hne).sub ((hasDerivAt_id v).const_mul K)
      simp only [mul_one, Function.comp_apply] at this
      exact this.hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := hC' v t (habs v (Ioo_subset_Icc_self hv))
      linarith
  have hm := hmono (a := -θ) (b := θ) ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  simp only at hm
  have h1 := Gf_ne (D := D) (u := u) (β := β) (by linarith) hu hβ hQ (hpos θ (by rw [abs_of_pos hθ0]; exact hθ))
  have h2 := Gf_ne (D := D) (u := u) (β := β) (by linarith) hu hβ hQ
    (hpos (-θ) (by rw [abs_neg, abs_of_pos hθ0]; exact hθ))
  have hp1 := norm_pos_iff.mpr h1
  have hp2 := norm_pos_iff.mpr h2
  have : Real.log ‖Gf D u β Q (1 / 2 + pt (-θ) t)‖ ≤
      Real.log ‖Gf D u β Q (1 / 2 + pt θ t)‖ - 2 * θ * K := by
    linarith
  calc ‖Gf D u β Q (1 / 2 + pt (-θ) t)‖ = Real.exp (Real.log ‖Gf D u β Q (1 / 2 + pt (-θ) t)‖) :=
        (Real.exp_log hp2).symm
    _ ≤ Real.exp (Real.log ‖Gf D u β Q (1 / 2 + pt θ t)‖ - 2 * θ * K) := Real.exp_le_exp.mpr this
    _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp1]
        exact mul_comm _ _

def Ef (D u : ℝ) {n : ℕ} (β : Fin n → ℝ) (Q θ r t : ℝ) : ℝ :=
  Real.exp (2 * θ * r * Real.log (Q * (2 + |t|))) * ‖Gf D u β Q (1 / 2 + pt (-θ) t)‖ /
    ‖Gf D u β Q (1 / 2 + pt θ t)‖

lemma Ef_bound (hD : 1 ≤ D) (hu : 0 ≤ u) (hβ : ∀ j, 0 < β j) (hQ : 0 < Q) {C' : ℝ}
    (hC' : ∀ x t : ℝ, |x| ≤ 1 / 4 → Real.log Q + D * Real.log (2 + |t|) - C' ≤
      (deriv (Gf D u β Q) (1 / 2 + pt x t) / Gf D u β Q (1 / 2 + pt x t)).re)
    {θ r : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) (t : ℝ) :
    Ef D u β Q θ r t ≤
      Real.exp (2 * θ * C') * Q ^ (-(2 * θ * (1 - r))) * (2 + |t|) ^ (-(2 * θ * (D - r))) := by
  have hR := Gf_ratio hD hu hβ hQ hC' hθ0 hθ t
  have h1 := Gf_ne (D := D) (u := u) (β := β) (by linarith) hu hβ hQ
    (show 0 < (1 / 2 + pt θ t).re by simp; linarith)
  have hp1 := norm_pos_iff.mpr h1
  have ht : (0 : ℝ) < 2 + |t| := by positivity
  unfold Ef
  rw [div_le_iff₀ hp1]
  calc Real.exp (2 * θ * r * Real.log (Q * (2 + |t|))) * ‖Gf D u β Q (1 / 2 + pt (-θ) t)‖
      ≤ Real.exp (2 * θ * r * Real.log (Q * (2 + |t|))) *
        (Real.exp (-(2 * θ * (Real.log Q + D * Real.log (2 + |t|) - C'))) *
          ‖Gf D u β Q (1 / 2 + pt θ t)‖) :=
        mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
    _ = _ := by
        rw [Real.rpow_def_of_pos hQ, Real.rpow_def_of_pos ht, Real.log_mul hQ.ne' ht.ne', ← mul_assoc,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

lemma Ef_cont (hD : 1 ≤ D) (hu : 0 ≤ u) (hβ : ∀ j, 0 < β j) (hQ : 0 < Q) {θ r : ℝ}
    (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 4) : Continuous (Ef D u β Q θ r) := by
  have hℓc : Continuous (fun t : ℝ => Real.log (Q * (2 + |t|))) :=
    (continuous_const.mul (continuous_const.add continuous_abs)).log fun t =>
      (mul_pos hQ (by positivity : (0:ℝ) < 2 + |t|)).ne'
  have hm := Gf_line_cont (D := D) (u := u) (β := β) (by linarith) hu hQ (x := -θ)
    (by rw [abs_neg, abs_of_pos hθ0]; exact hθ)
  have hp := Gf_line_cont (D := D) (u := u) (β := β) (by linarith) hu hQ (x := θ) (by rw [abs_of_pos hθ0]; exact hθ)
  exact ((Real.continuous_exp.comp (continuous_const.mul hℓc)).mul hm.norm).div hp.norm
    fun t => norm_ne_zero_iff.2 (Gf_ne (D := D) (u := u) (β := β) (by linarith) hu hβ hQ
      (show 0 < (1 / 2 + pt θ t).re by simp; linarith))

lemma int_bound {E : ℝ → ℝ} {M0 a b : ℝ} (hE0 : ∀ t, 0 ≤ E t) (hEc : Continuous E)
    (hE : ∀ t, E t ≤ M0 * Q ^ (-a) * (2 + |t|) ^ (-b)) (hb : 1 < b) (hQ : 1 ≤ Q) :
    Integrable (fun t => E t * Real.log (Q * (2 + |t|)) ^ 2) ∧
      ∫ t, E t * Real.log (Q * (2 + |t|)) ^ 2 ≤
        M0 * Q ^ (-a) * (2 * Real.log Q ^ 2 + 2 / ((b - 1) / 4) ^ 2) *
          ∫ t, (2 + |t|) ^ (-((b + 1) / 2)) := by
  set e := (b - 1) / 4 with he
  have he0 : 0 < e := by rw [he]; linarith
  have hσ : 1 < (b + 1) / 2 := by linarith
  have hQ0 : 0 < Q := by linarith
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  set C := M0 * Q ^ (-a) * (2 * Real.log Q ^ 2 + 2 / e ^ 2)
  have hg : Integrable (fun t : ℝ => C * (2 + |t|) ^ (-((b + 1) / 2))) :=
    (integrable_two_add_rpow hσ).const_mul C
  have hℓc : Continuous (fun t : ℝ => Real.log (Q * (2 + |t|))) :=
    (continuous_const.mul (continuous_const.add continuous_abs)).log fun t =>
      (mul_pos hQ0 (by positivity : (0:ℝ) < 2 + |t|)).ne'
  have hpt : ∀ t, E t * Real.log (Q * (2 + |t|)) ^ 2 ≤ C * (2 + |t|) ^ (-((b + 1) / 2)) := by
    intro t
    set y := 2 + |t| with hy
    have hy1 : 1 ≤ y := by rw [hy]; linarith [abs_nonneg t]
    have hy0 : 0 < y := by linarith
    set L := Real.log y
    have hL0 : 0 ≤ L := Real.log_nonneg hy1
    have hM0 : 0 ≤ M0 * Q ^ (-a) := by
      have := (hE0 t).trans (hE t)
      have h2 : 0 < y ^ (-b) := Real.rpow_pos_of_pos hy0 _
      by_contra hc
      push Not at hc
      nlinarith
    have hl : Real.log (Q * y) ^ 2 ≤ 2 * Real.log Q ^ 2 + 2 * L ^ 2 := by
      rw [Real.log_mul hQ0.ne' hy0.ne']
      nlinarith [sq_nonneg (Real.log Q - L)]
    have hL : L ≤ y ^ e / e := Real.log_le_rpow_div hy0.le he0
    have hL2 : L ^ 2 ≤ y ^ (2 * e) / e ^ 2 := by
      have h1 := pow_le_pow_left₀ hL0 hL 2
      have e2 : (y ^ e) ^ 2 = y ^ (2 * e) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
        push_cast
        ring_nf
      rwa [div_pow, e2] at h1
    have hyb : y ^ (-b) ≤ y ^ (-((b + 1) / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    have hyb2 : y ^ (-b) * y ^ (2 * e) = y ^ (-((b + 1) / 2)) := by
      rw [← Real.rpow_add hy0]; congr 1; rw [he]; ring
    have hyp : 0 ≤ y ^ (-b) := (Real.rpow_pos_of_pos hy0 _).le
    calc E t * Real.log (Q * y) ^ 2 ≤ M0 * Q ^ (-a) * y ^ (-b) * Real.log (Q * y) ^ 2 :=
          mul_le_mul_of_nonneg_right (hE t) (sq_nonneg _)
      _ ≤ M0 * Q ^ (-a) * y ^ (-b) * (2 * Real.log Q ^ 2 + 2 * L ^ 2) :=
          mul_le_mul_of_nonneg_left hl (mul_nonneg hM0 hyp)
      _ = M0 * Q ^ (-a) * (2 * Real.log Q ^ 2 * y ^ (-b) + 2 * (y ^ (-b) * L ^ 2)) := by ring
      _ ≤ M0 * Q ^ (-a) * (2 * Real.log Q ^ 2 * y ^ (-((b + 1) / 2)) +
            2 * (y ^ (-((b + 1) / 2)) / e ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hM0
          · exact mul_le_mul_of_nonneg_left hyb (by positivity)
          · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            calc y ^ (-b) * L ^ 2 ≤ y ^ (-b) * (y ^ (2 * e) / e ^ 2) :=
                  mul_le_mul_of_nonneg_left hL2 hyp
              _ = y ^ (-((b + 1) / 2)) / e ^ 2 := by rw [← hyb2]; ring
      _ = C * y ^ (-((b + 1) / 2)) := by ring
  have hmeas : AEStronglyMeasurable (fun t => E t * Real.log (Q * (2 + |t|)) ^ 2) volume :=
    (hEc.mul (hℓc.pow 2)).aestronglyMeasurable
  have hint : Integrable (fun t => E t * Real.log (Q * (2 + |t|)) ^ 2) :=
    hg.mono' hmeas (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hE0 t) (sq_nonneg _))]
      exact hpt t)
  refine ⟨hint, (integral_mono hint hg hpt).trans (le_of_eq ?_)⟩
  exact integral_const_mul C _

end Gf

theorem twdata_b (P : Params) (hr : P.r ≤ 1 / 8) {D u : ℝ} (hD : 1 ≤ D) (hu : 0 ≤ u) {n : ℕ}
    (β : Fin n → ℝ) (hβ : ∀ j, 0 < β j) (hb : 1 < 2 * P.θ * (D - P.r)) {X : Chars Unit}
    (hq : ∀ i, X.q i = 1) {ε : ℝ} (hε : 0 < ε) (ℓ0 : ℝ) :
    ∀ᶠ Q in atTop, ∃ Γ : GammaData P X, (∀ s, Γ.G () s = Gf D u β Q s) ∧ Γ.ω () = 1 ∧
      (∀ t, Γ.ℓ () t = Real.log (Q * (2 + |t|))) ∧ (∀ t, ℓ0 ≤ Γ.ℓ () t) ∧ Γ.η ≤ ε := by
  have hθ0 := P.θ_pos
  have hθ : P.θ ≤ 1 / 4 := P.θ_lt.le
  have hr0 := P.r_pos
  obtain ⟨C', hC'⟩ := Gf_lower (β := β) hD hu hβ
  set a := 2 * P.θ * (1 - P.r) with ha
  have ha0 : 0 < a := by rw [ha]; nlinarith
  set b := 2 * P.θ * (D - P.r) with hbdef
  set e := (b - 1) / 4 with he
  have he0 : 0 < e := by rw [he]; linarith
  set M0 := Real.exp (2 * P.θ * C')
  have hM0 : 0 < M0 := Real.exp_pos _
  set Iσ := ∫ t : ℝ, (2 + |t|) ^ (-((b + 1) / 2))
  have hI : 0 ≤ Iσ := integral_nonneg fun t => (Real.rpow_pos_of_pos (by positivity) _).le
  set Z := M0 * Iσ * (32 / a ^ 2 + 2 / e ^ 2)
  have hZ : 0 ≤ Z := by positivity
  set δ := min (ε / (Z + 1)) (1 / (2 * (M0 + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  set m := max (8 * C' / 3) (max 1 ℓ0)
  filter_upwards [(tendsto_rpow_neg_atTop (y := a / 2) (by positivity)).eventually (Iic_mem_nhds hδ),
    eventually_ge_atTop (max 1 (Real.exp m))] with Q hQδ hQ0
  have hQ1 : 1 ≤ Q := (le_max_left _ _).trans hQ0
  have hQ : 0 < Q := by linarith
  have hlogQ : m ≤ Real.log Q := (Real.le_log_iff_exp_le hQ).2 ((le_max_right _ _).trans hQ0)
  have hm1 : 8 * C' / 3 ≤ Real.log Q := (le_max_left _ _).trans hlogQ
  have hm2 : 1 ≤ Real.log Q := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogQ
  have hm3 : ℓ0 ≤ Real.log Q := ((le_max_right _ _).trans (le_max_right _ _)).trans hlogQ
  have hQδ' : Q ^ (-(a / 2)) ≤ δ := hQδ
  have hQa : Q ^ (-a) ≤ Q ^ (-(a / 2)) := Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
  have hC'Q := hC' Q hQ
  have hEb := Ef_bound (r := P.r) hD hu hβ hQ hC'Q hθ0 hθ
  have hE0 : ∀ t, 0 ≤ Ef D u β Q P.θ P.r t := fun t => by unfold Ef; positivity
  have hℓ : ∀ t, Real.log Q ≤ Real.log (Q * (2 + |t|)) := fun t =>
    Real.log_le_log hQ (by nlinarith [abs_nonneg t])
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hdiff : DifferentiableOn ℂ (Gf D u β Q) {z : ℂ | 0 < z.re} := fun z hz =>
    (Gf_diff (D := D) (u := u) (β := β) (by linarith) hu hQ hz).differentiableWithinAt
  have hpos : ∀ s : ℂ, 1 / 2 - P.θ ≤ s.re → 0 < s.re := fun s hs => by linarith
  have hb' : 1 < b := hb
  obtain ⟨hint, hintb⟩ := int_bound (Q := Q) hE0 (Ef_cont hD hu hβ hQ hθ0 hθ) hEb hb' hQ1
  refine ⟨{
    G := fun _ => Gf D u β Q
    ω := fun _ => 1
    ℓ := fun _ t => Real.log (Q * (2 + |t|))
    E := fun _ t => Ef D u β Q P.θ P.r t
    G_an := fun _ s hs => hdiff.analyticAt (hU.mem_nhds (hpos s hs))
    G_ne := fun _ s hs => Gf_ne (by linarith) hu hβ hQ (hpos s hs)
    G_bar := fun _ s _ => (Gf_conj hQ s).symm
    ω_norm := fun _ => norm_one
    ω_bar := fun _ => (map_one _).symm
    ℓ_cont := fun _ => (continuous_const.mul (continuous_const.add continuous_abs)).log
      fun t => (mul_pos hQ (by positivity : (0:ℝ) < 2 + |t|)).ne'
    ℓ_one := fun _ t => hm2.trans (hℓ t)
    ℓ_bar := fun _ _ => rfl
    ℓ_even := fun _ t => by simp only [abs_neg]
    ℓ_log := fun i t => by
      rw [hq]
      exact Real.log_le_log (by positivity) (by nlinarith [abs_nonneg t])
    E_nonneg := fun _ t => hE0 t
    E_half := fun _ t => by
      have h1 := hEb t
      have h2 : (2 + |t|) ^ (-(2 * P.θ * (D - P.r))) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by linarith)
      have h3 : Q ^ (-a) ≤ 1 / (2 * (M0 + 1)) := (hQa.trans hQδ').trans (min_le_right _ _)
      have h4 : M0 * Q ^ (-a) * (2 + |t|) ^ (-(2 * P.θ * (D - P.r))) ≤ M0 * (1 / (2 * (M0 + 1))) :=
        by
          have hq0 : 0 ≤ Q ^ (-a) := (Real.rpow_pos_of_pos hQ _).le
          calc M0 * Q ^ (-a) * (2 + |t|) ^ (-(2 * P.θ * (D - P.r))) ≤ M0 * Q ^ (-a) * 1 :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ ≤ M0 * (1 / (2 * (M0 + 1))) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h3 hM0.le
      have h5 : M0 * (1 / (2 * (M0 + 1))) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
    E_bar := fun _ _ => rfl
    G3 := fun _ x t hx => by
      have h1 := hC'Q x t (hx.trans hθ)
      rw [Real.log_mul hQ.ne' (by positivity)]
      have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      have h2 : (1 / 2 + P.r) * Real.log Q ≤ 5 / 8 * Real.log Q :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h3 : (1 / 2 + P.r) * Real.log (2 + |t|) ≤ D * Real.log (2 + |t|) :=
        mul_le_mul_of_nonneg_right (by linarith) hL
      rw [mul_add]
      linarith
    G4 := fun _ t => by
      have h1 := Gf_ne (D := D) (u := u) (β := β) (by linarith) hu hβ hQ
        (show 0 < (1 / 2 + pt P.θ t).re by simp; linarith)
      refine le_of_eq ?_
      unfold Ef
      rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h1)]
    int := fun _ => hint
    summ := (hasSum_fintype _).summable }, fun _ => rfl, rfl, fun _ => rfl,
    fun t => hm3.trans (hℓ t), ?_⟩
  show ∑' _ : Unit, ∫ t, Ef D u β Q P.θ P.r t * Real.log (Q * (2 + |t|)) ^ 2 ≤ ε
  rw [tsum_fintype, Fintype.sum_unique]
  refine hintb.trans ?_
  have hlog4 : Real.log Q ≤ Q ^ (a / 4) / (a / 4) := Real.log_le_rpow_div hQ.le (by positivity)
  have hlog2 : Real.log Q ^ 2 ≤ 16 / a ^ 2 * Q ^ (a / 2) := by
    have h1 := pow_le_pow_left₀ (by linarith) hlog4 2
    have e1 : (Q ^ (a / 4) / (a / 4)) ^ 2 = 16 / a ^ 2 * Q ^ (a / 2) := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
      field_simp
      ring_nf
    linarith
  have hQq : Q ^ (-a) * Q ^ (a / 2) = Q ^ (-(a / 2)) := by
    rw [← Real.rpow_add hQ]; ring_nf
  have hq0 : 0 ≤ Q ^ (-a) := (Real.rpow_pos_of_pos hQ _).le
  have hq1 : 0 ≤ Q ^ (-(a / 2)) := (Real.rpow_pos_of_pos hQ _).le
  have k1 : Q ^ (-a) * (2 * Real.log Q ^ 2 + 2 / e ^ 2) ≤
      Q ^ (-(a / 2)) * (32 / a ^ 2 + 2 / e ^ 2) := by
    have := mul_le_mul_of_nonneg_left hlog2 hq0
    have h2 : Q ^ (-a) * (16 / a ^ 2 * Q ^ (a / 2)) = 16 / a ^ 2 * Q ^ (-(a / 2)) := by
      rw [← hQq]; ring
    have h3 := mul_le_mul_of_nonneg_right hQa (by positivity : (0 : ℝ) ≤ 2 / e ^ 2)
    calc Q ^ (-a) * (2 * Real.log Q ^ 2 + 2 / e ^ 2)
        = 2 * (Q ^ (-a) * Real.log Q ^ 2) + Q ^ (-a) * (2 / e ^ 2) := by ring
      _ ≤ 2 * (16 / a ^ 2 * Q ^ (-(a / 2))) + Q ^ (-(a / 2)) * (2 / e ^ 2) := by linarith
      _ = Q ^ (-(a / 2)) * (32 / a ^ 2 + 2 / e ^ 2) := by ring
  have k2 : M0 * Q ^ (-a) * (2 * Real.log Q ^ 2 + 2 / e ^ 2) * Iσ ≤ Z * Q ^ (-(a / 2)) := by
    have := mul_le_mul_of_nonneg_left k1 (mul_nonneg hM0.le hI)
    calc M0 * Q ^ (-a) * (2 * Real.log Q ^ 2 + 2 / e ^ 2) * Iσ
        = M0 * Iσ * (Q ^ (-a) * (2 * Real.log Q ^ 2 + 2 / e ^ 2)) := by ring
      _ ≤ M0 * Iσ * (Q ^ (-(a / 2)) * (32 / a ^ 2 + 2 / e ^ 2)) := this
      _ = Z * Q ^ (-(a / 2)) := by ring
  have k3 : Z * Q ^ (-(a / 2)) ≤ Z * (ε / (Z + 1)) :=
    mul_le_mul_of_nonneg_left (hQδ'.trans (min_le_left _ _)) hZ
  have k4 : Z * (ε / (Z + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Selberg.Reflection

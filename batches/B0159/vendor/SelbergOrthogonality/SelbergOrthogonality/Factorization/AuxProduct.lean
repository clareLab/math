module

public import SelbergOrthogonality.Factorization.Basic
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import SelbergOrthogonality.MellinGrowth

@[expose] public section

noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate
namespace Selberg

theorem FiniteOrder.affine {f : ℂ → ℂ} (hf : FiniteOrder f) (a b : ℂ) :
    FiniteOrder (fun z => f (a * z + b)) := by
  obtain ⟨C, hC, d, hd⟩ := hf
  refine ⟨C * (1 + ‖a‖ + ‖b‖) ^ d, by positivity, d, fun z => (hd _).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply pow_le_pow_left₀ (by positivity)
  have h := norm_add_le (a * z) b
  rw [norm_mul] at h
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg z, mul_nonneg (norm_nonneg a) (norm_nonneg z),
    mul_nonneg (norm_nonneg b) (norm_nonneg z)]

theorem finiteOrder_inv_gamma (a b : ℂ) :
    FiniteOrder (fun z => (Complex.Gamma (a * z + b))⁻¹) :=
  reciprocal_gamma_growth.finiteOrder.affine a b

theorem finiteOrder_cpow_neg {q : ℝ} (hq : 0 < q) : FiniteOrder (fun z : ℂ => (q : ℂ) ^ (-z)) :=
  (cpow_neg_growth hq).finiteOrder

theorem differentiable_inv_gamma (a b : ℂ) :
    Differentiable ℂ (fun z => (Complex.Gamma (a * z + b))⁻¹) := by
  have := Complex.differentiable_one_div_Gamma.comp (f := fun z : ℂ => a * z + b) (by fun_prop)
  simpa [Function.comp_def, one_div] using this

theorem differentiable_cpow_neg {q : ℝ} (hq : 0 < q) :
    Differentiable ℂ (fun z : ℂ => (q : ℂ) ^ (-z)) :=
  differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hq.ne'))

structure AuxProduct (D u : ℝ) {n : ℕ} (β : Fin n → ℝ) (Q : ℝ) where
  t : ℕ → ℝ
  Λ : ℂ → ℂ
  pos : 0 < Q
  bound : ∀ p, p.Prime → |t p| ≤ 1
  summable : Summable (fun p : Nat.Primes => |t p| / (p : ℝ))
  entire : Differentiable ℂ Λ
  order : FiniteOrder Λ
  series : ∀ s : ℂ, 1 < s.re → Λ s = ((Q * π ^ (-D) : ℝ) : ℂ) ^ s *
    Complex.Gamma (D * s + u) * (∏ j, (s + β j)) * LSeries (cmult fun p => (t p : ℂ)) s
  symm : ∀ s, Λ (1 - s) = Λ s
  real : ∀ s, Λ (conj s) = conj (Λ s)
  zeros : ∀ s, Λ s = 0 → s.re = 1 / 2 ∧ deriv Λ s ≠ 0

namespace AuxProduct
variable {D u : ℝ} {n : ℕ} {β : Fin n → ℝ} {Q : ℝ} (X : AuxProduct D u β Q)

def coeff : Coeff := cmult fun p => (X.t p : ℂ)

def q (_ : AuxProduct D u β Q) : ℝ := Q * π ^ (-D)

theorem q_pos : 0 < X.q := mul_pos X.pos (rpow_pos_of_pos pi_pos _)

theorem coeff_norm (p : ℕ) (hp : p.Prime) : ‖((X.t p : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact X.bound p hp

theorem coeff_ramanujan : Ramanujan X.coeff := cmult_ramanujan X.coeff_norm

theorem coeff_euler : Euler X.coeff := cmult_euler X.coeff_norm

theorem coeff_mult : X.coeff.IsMultiplicative := cmult_mult _

theorem reflect (w : ℂ) : conj (X.Λ (1 - conj w)) = X.Λ w := by
  rw [show 1 - conj w = conj (1 - w) by simp, X.real, starRingEnd_self_apply, X.symm]

def h (s : ℂ) : ℂ := X.Λ s * (X.q : ℂ) ^ (-s) * (Complex.Gamma (D * s + u))⁻¹

theorem h_entire : Differentiable ℂ X.h :=
  (X.entire.mul (differentiable_cpow_neg X.q_pos)).mul (differentiable_inv_gamma _ _)

theorem h_order : FiniteOrder X.h :=
  (X.order.mul (finiteOrder_cpow_neg X.q_pos)).mul (finiteOrder_inv_gamma _ _)

theorem cpow_q_ne (s : ℂ) : (X.q : ℂ) ^ s ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr X.q_pos.ne'))

theorem cpow_q_mul_neg (s : ℂ) : (X.q : ℂ) ^ s * (X.q : ℂ) ^ (-s) = 1 := by
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr X.q_pos.ne'), add_neg_cancel,
    Complex.cpow_zero]

theorem complete {s : ℂ} (hg : Complex.Gamma (D * s + u) ≠ 0) :
    (X.q : ℂ) ^ s * Complex.Gamma (D * s + u) * X.h s = X.Λ s := by
  unfold h
  calc (X.q : ℂ) ^ s * Complex.Gamma (D * s + u) *
        (X.Λ s * (X.q : ℂ) ^ (-s) * (Complex.Gamma (D * s + u))⁻¹)
      = ((X.q : ℂ) ^ s * (X.q : ℂ) ^ (-s)) * X.Λ s *
          (Complex.Gamma (D * s + u) * (Complex.Gamma (D * s + u))⁻¹) := by ring
    _ = X.Λ s := by rw [X.cpow_q_mul_neg s, mul_inv_cancel₀ hg]; ring

theorem gamma_ne_of_re_pos (hD : 0 < D) (hu : 0 ≤ u) {s : ℂ} (hs : 0 < s.re) :
    Complex.Gamma (D * s + u) ≠ 0 := by
  apply Complex.Gamma_ne_zero_of_re_pos
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  positivity

theorem h_series (hD : 0 < D) (hu : 0 ≤ u) {s : ℂ} (hs : 1 < s.re) :
    X.h s = (∏ j, (s + β j)) * LSeries X.coeff s := by
  have hg := gamma_ne_of_re_pos hD hu (zero_lt_one.trans hs)
  have hc := X.complete hg
  rw [X.series s hs] at hc
  have hq := X.cpow_q_ne s
  unfold coeff q at *
  apply mul_left_cancel₀ (mul_ne_zero hq hg)
  rw [hc]
  ring

theorem h_ne {s : ℂ} (hs : s.re ≠ 1 / 2) (hg : ∀ k : ℕ, (D : ℂ) * s + u ≠ -k) : X.h s ≠ 0 := by
  unfold h
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (inv_ne_zero ?_)
  · exact fun h0 => hs (X.zeros s h0).1
  · exact Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr X.q_pos.ne'))
  · intro h0
    obtain ⟨k, hk⟩ := (Complex.Gamma_eq_zero_iff _).mp h0
    exact hg k hk

theorem h_zero {s : ℂ} {k : ℕ} (hk : (D : ℂ) * s + u = -k) : X.h s = 0 := by
  unfold h
  rw [hk, Complex.Gamma_neg_nat_eq_zero, inv_zero, mul_zero]

theorem h_strip_zero (hD : 0 < D) (hu : 0 ≤ u) {s : ℂ} (hs : 0 < s.re) (h0 : X.h s = 0) :
    s.re = 1 / 2 := by
  have hc := X.complete (gamma_ne_of_re_pos hD hu hs)
  rw [h0, mul_zero] at hc
  exact (X.zeros s hc.symm).1

def c (T : ℝ) : ℂ := (X.q : ℂ) ^ ((T : ℂ) * Complex.I)

theorem c_ne (T : ℝ) : X.c T ≠ 0 := X.cpow_q_ne _

def arch (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) : Archimedean :=
  Archimedean.ofFamily X.q X.q_pos (ι := Unit) (fun _ => D)
    (fun _ => (u : ℂ) - T * D * Complex.I) (fun _ => hD) (fun _ => by simpa using hu)
    (X.c T / conj (X.c T)) (norm_div_conj (X.c_ne T))

theorem arch_factor (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) (s : ℂ) :
    (X.arch hu hD T).factor s =
      X.c T * ((X.q : ℂ) ^ (s - T * Complex.I) * Complex.Gamma (D * (s - T * Complex.I) + u)) := by
  unfold arch
  rw [Archimedean.ofFamily_factor]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  unfold c
  rw [Complex.cpow_sub _ _ (Complex.ofReal_ne_zero.mpr X.q_pos.ne')]
  field_simp [X.cpow_q_ne ((T : ℂ) * Complex.I)]
  ring_nf

theorem arch_degree (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) : (X.arch hu hD T).degree = 2 * D := by
  unfold arch
  rw [Archimedean.ofFamily_degree]
  simp

theorem arch_root (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) :
    (X.arch hu hD T).root = X.c T / conj (X.c T) := rfl

def hT (T : ℝ) (s : ℂ) : ℂ := X.h (s - T * Complex.I)

theorem hT_entire (T : ℝ) : Differentiable ℂ (X.hT T) :=
  X.h_entire.comp (differentiable_id.sub_const _)

theorem hT_order (T : ℝ) : FiniteOrder (X.hT T) := by
  have := X.h_order.affine 1 (-(T * Complex.I))
  convert this using 1
  funext z
  simp [hT, sub_eq_add_neg]

theorem hT_equation (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      (X.arch hu hD T).factor s * X.hT T s =
        (X.arch hu hD T).root * conj ((X.arch hu hD T).factor (1 - conj s) * X.hT T (1 - conj s)) := by
  refine strip_equation (X := fun s => X.Λ (s - T * Complex.I)) (ω := 1) (X.c_ne T) ?_ ?_
    (by rw [arch_root, one_mul])
  · intro s h1 _
    rw [arch_factor, hT, mul_assoc]
    congr 1
    apply X.complete
    apply gamma_ne_of_re_pos hD hu
    simpa using h1
  · intro s _ _
    rw [one_mul, ← X.reflect (s - T * Complex.I)]
    congr 2
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

theorem hT_strip_zero (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) {s : ℂ} (hs : 0 < s.re)
    (h0 : X.hT T s = 0) : s.re = 1 / 2 := by
  have := X.h_strip_zero hD hu (s := s - T * Complex.I) (by simpa using hs) h0
  simpa using this

theorem continuation (hn : n = 0) (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) :
    Continuation (twistI T X.coeff) (X.arch hu hD T) 0 (X.hT T) := by
  subst hn
  refine ⟨X.hT_entire T, X.hT_order T, fun s hs => ?_, fun s h1 h2 => ?_⟩
  · rw [pow_zero, div_one]
    apply twistI_hasSum
    have hs' : 1 < (s - T * Complex.I).re := by simpa using hs
    have := (X.coeff_ramanujan.summable hs').LSeriesHasSum
    rw [hT, X.h_series hD hu hs']
    simpa using this
  · simpa using X.hT_equation hu hD T s h1 h2

def pole (_ : AuxProduct D u β Q) (T : ℝ) (hn : n = 1) : ℂ := -(β (Fin.cast hn.symm 0) : ℂ) + T * Complex.I

theorem polar (hn : n = 1) (hβ : ∀ j, 0 < β j) (hu : 0 ≤ u) (hD : 0 < D) (T : ℝ) :
    Polar (twistI T X.coeff) (X.arch hu hD T) (X.pole T hn) (X.hT T) := by
  subst hn
  refine ⟨X.hT_entire T, X.hT_order T, fun s hs => ?_, X.hT_equation hu hD T⟩
  apply twistI_hasSum
  have hs' : 1 < (s - T * Complex.I).re := by simpa using hs
  have := (X.coeff_ramanujan.summable hs').LSeriesHasSum
  have hne : s - X.pole T rfl ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp [pole] at this
    linarith [hβ 0]
  rw [hT, X.h_series hD hu hs']
  convert this using 1
  rw [Fin.prod_univ_one]
  field_simp
  unfold pole
  simp
  ring

end AuxProduct

def cmultHom (c : ℕ → ℂ) (s : ℂ) (_hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := LSeries.term (cmult c) s n
  map_zero' := LSeries.term_zero _ _
  map_one' := by
    rw [LSeries.term_of_ne_zero one_ne_zero, cmult_one]
    simp
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, cmult_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    field_simp

theorem cmult_lseries_exp {c : ℕ → ℂ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    LSeries (cmult c) s = Complex.exp (∑' p : Nat.Primes, ∑' k : ℕ,
      c p ^ (k + 1) * (p : ℂ) ^ (-(((k : ℂ) + 1) * s)) / ((k : ℂ) + 1)) := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  have hsum : LSeriesSummable (cmult c) s :=
    LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => by simpa using cmult_norm_le hc n⟩
  have h := EulerProduct.exp_tsum_primes_log_eq_tsum (f := cmultHom c s hs0) hsum.norm
  change _ = LSeries (cmult c) s at h
  rw [← h]
  congr 1
  refine tsum_congr fun p => ?_
  have hp := p.prop
  have hz : ‖c p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp.pos]
    have h1 := hc p hp
    have h2 : (p : ℝ) ^ (-s).re < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp; linarith)
    nlinarith [norm_nonneg (c p), Real.rpow_nonneg (Nat.cast_nonneg (p : ℕ)) (-s).re]
  have hf : cmultHom c s hs0 p = c p * (p : ℂ) ^ (-s) := by
    change LSeries.term (cmult c) s p = _
    rw [LSeries.term_of_ne_zero hp.ne_zero, cmult_prime c hp, div_eq_mul_inv,
      Complex.cpow_neg]
  rw [hf, ← (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [mul_pow, ← Complex.cpow_nat_mul]
  push_cast
  ring_nf

theorem norm_gamma_le {w : ℂ} (hw : 0 < w.re) : ‖Complex.Gamma w‖ ≤ Real.Gamma w.re := by
  rw [Complex.Gamma_eq_integral hw, Real.Gamma_eq_integral hw, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans
    (le_of_eq (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

theorem real_gamma_le {x : ℝ} (hx : 0 < x) : Real.Gamma x ≤ 2 / x * Real.exp (2 * x ^ 2) := by
  have h1 : Real.Gamma (x + 1) ≤ 2 * Real.exp (2 * x ^ 2) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    have hint := (integrableOn_exp_mul_Ioi (a := -(1 / 2)) (by norm_num) 0).const_mul
      (Real.exp (2 * x ^ 2))
    calc ∫ t in Set.Ioi 0, Real.exp (-t) * t ^ (x + 1 - 1)
        ≤ ∫ t in Set.Ioi 0, Real.exp (2 * x ^ 2) * Real.exp (-(1 / 2) * t) := by
          refine MeasureTheory.setIntegral_mono_on (Real.GammaIntegral_convergent (by linarith)) hint
            measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          have hb := rpow_exp_bound ht0 hx.le (by norm_num : (0 : ℝ) < 1 / 2)
          rw [add_sub_cancel_right]
          calc Real.exp (-t) * t ^ x = (t ^ x * Real.exp (-(1 / 2) * t)) * Real.exp (-(1 / 2) * t) := by
                rw [mul_assoc, ← Real.exp_add, show -(1 / 2) * t + -(1 / 2) * t = -t by ring,
                  mul_comm]
            _ ≤ Real.exp (x ^ 2 / (1 / 2)) * Real.exp (-(1 / 2) * t) :=
                mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
            _ = _ := by rw [show x ^ 2 / (1 / 2) = 2 * x ^ 2 by ring]
      _ = 2 * Real.exp (2 * x ^ 2) := by
          rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by norm_num)]
          simp
          ring
  rw [Real.Gamma_add_one hx.ne'] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hx]
  linarith

end Selberg

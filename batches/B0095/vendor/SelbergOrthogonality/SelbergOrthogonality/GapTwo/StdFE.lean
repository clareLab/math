module

public import SelbergOrthogonality.GapTwo.StdKernel

@[expose] public section

noncomputable section

open Real Finset Filter Topology
open scoped ComplexConjugate

namespace Selberg.GapTwo.Std

open Selberg

def gbar (g : ℂ → ℂ) (u : ℂ) : ℂ := conj (g (conj u))

theorem differentiable_gbar {g : ℂ → ℂ} (hg : Differentiable ℂ g) : Differentiable ℂ (gbar g) := by
  intro u
  have := DifferentiableAt.conj_conj (hg (conj u))
  rw [Complex.conj_conj] at this
  exact this

theorem not_pole_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m h
  rw [h] at hz
  simp only [Complex.neg_re, Complex.natCast_re] at hz
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem re_num_pos (A : Archimedean) (j : Fin A.r) {u : ℂ} (hu : u.re < 1) :
    0 < ((A.weight j : ℂ) * (1 - u) + conj (A.shift j)).re := by
  have hw := A.hw j
  have hs := A.hs j
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.one_re, Complex.sub_im, Complex.one_im, zero_mul, sub_zero, Complex.conj_re]
  nlinarith

theorem differentiableAt_Rt (A : Archimedean) {u : ℂ} (hu : u.re < 1) :
    DifferentiableAt ℂ (Rt A) u := by
  have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
  unfold Rt
  refine DifferentiableAt.mul ?_ ?_
  · exact (differentiableAt_const _).sub (differentiableAt_id.const_mul _) |>.const_cpow (Or.inl hQ)
  · have := DifferentiableAt.finsetProd (u := Finset.univ) (x := u)
      (f := fun j (v : ℂ) => Complex.Gamma ((A.weight j : ℂ) * (1 - v) + conj (A.shift j)) *
        (Complex.Gamma ((A.weight j : ℂ) * v + A.shift j))⁻¹) (fun j _ => by
        refine DifferentiableAt.mul ?_ ?_
        · exact (Complex.differentiableAt_Gamma _ (not_pole_of_re_pos (re_num_pos A j hu))).comp u
            (by fun_prop)
        · exact (Complex.differentiable_one_div_Gamma _).comp u (by fun_prop))
    convert this using 1
    funext v
    simp [Finset.prod_apply]

theorem std_factor_ne_zero (A : Archimedean) {u : ℂ} (hu : 0 < u.re) : A.factor u ≠ 0 := by
  unfold Archimedean.factor
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => Complex.Gamma_ne_zero_of_re_pos ?_)
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr A.hQ.ne')]
    exact Complex.exp_ne_zero _
  · have hw := A.hw j
    have hs := A.hs j
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    nlinarith

theorem Rt_mul_factor (A : Archimedean) {u : ℂ} (hu : 0 < u.re) :
    Rt A u * A.factor u = (conjA A).factor (1 - u) := by
  have hQ : (A.Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr A.hQ.ne'
  unfold Rt Archimedean.factor conjA
  simp only
  rw [mul_mul_mul_comm, ← Complex.cpow_add _ _ hQ, ← Finset.prod_mul_distrib]
  congr 1
  · ring_nf
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hne : Complex.Gamma ((A.weight j : ℂ) * u + A.shift j) ≠ 0 := by
      refine Complex.Gamma_ne_zero_of_re_pos ?_
      have hw := A.hw j
      have hs := A.hs j
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      nlinarith
    rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]

theorem fe_strip {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g) {u : ℂ}
    (h0 : 0 < u.re) (h1 : u.re < 1) : g u = A.root * Rt A u * gbar g (1 - u) := by
  have he := h.equation u h0 h1
  simp only [pow_zero, div_one] at he
  have hc : conj (A.factor (1 - conj u) * g (1 - conj u)) =
      (conjA A).factor (1 - u) * gbar g (1 - u) := by
    rw [map_mul, factor_conjA]
    simp [gbar, map_sub, map_one]
  rw [hc, ← Rt_mul_factor A h0] at he
  have hne := std_factor_ne_zero A h0
  apply mul_left_cancel₀ hne
  rw [he]
  ring

theorem fe_ext {a : Coeff} {A : Archimedean} {g : ℂ → ℂ} (h : Continuation a A 0 g) {u : ℂ}
    (hu : u.re < 1) : g u = A.root * Rt A u * gbar g (1 - u) := by
  set V : Set ℂ := {u | u.re < 1} with hV
  have hVo : IsOpen V := isOpen_lt Complex.continuous_re continuous_const
  have hf : AnalyticOnNhd ℂ g V := h.entire.differentiableOn.analyticOnNhd hVo
  have hg : AnalyticOnNhd ℂ (fun u => A.root * Rt A u * gbar g (1 - u)) V := by
    refine DifferentiableOn.analyticOnNhd (fun u hu => ?_) hVo
    refine DifferentiableAt.differentiableWithinAt ?_
    refine ((differentiableAt_Rt A hu).const_mul _).mul ?_
    exact (differentiable_gbar h.entire _).comp u (by fun_prop)
  have hconn : IsPreconnected V := (convex_halfSpace_re_lt 1).isPreconnected
  have hmem : ((1 / 2 : ℝ) : ℂ) ∈ V := by simp [hV]; norm_num
  have hev : g =ᶠ[𝓝 ((1 / 2 : ℝ) : ℂ)] fun u => A.root * Rt A u * gbar g (1 - u) := by
    have hS : IsOpen {u : ℂ | 0 < u.re ∧ u.re < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
    filter_upwards [hS.mem_nhds (by simp; norm_num : ((1 / 2 : ℝ) : ℂ) ∈ {u : ℂ | 0 < u.re ∧ u.re < 1})]
      with u hu
    exact fe_strip h hu.1 hu.2
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconn hmem hev hu

end Selberg.GapTwo.Std

module

public import SelbergOrthogonality.TwistPrimitive.GammaLog
public import SelbergOrthogonality.ZeroCount.RvMArg

@[expose] public section

noncomputable section

open Complex Filter Topology Set
open scoped ComplexConjugate
open Selberg.Explicit

namespace Selberg.ZeroCount

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ}

def htop (A : Archimedean) : ℝ := ∑ j, |(A.shift j).im| / A.weight j

theorem htop_nonneg (A : Archimedean) : 0 ≤ htop A :=
  Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (A.hw j).le

theorem gamma_arg_im_pos (A : Archimedean) (j : Fin A.r) {s : ℂ} (hs : htop A < s.im) :
    0 < ((A.weight j : ℂ) * s + A.shift j).im := by
  have hj : |(A.shift j).im| / A.weight j ≤ htop A :=
    Finset.single_le_sum (f := fun j => |(A.shift j).im| / A.weight j)
      (fun j _ => div_nonneg (abs_nonneg _) (A.hw j).le) (Finset.mem_univ j)
  have hw := A.hw j
  have h1 := lt_of_le_of_lt hj hs
  rw [div_lt_iff₀ hw] at h1
  have e : ((A.weight j : ℂ) * s + A.shift j).im = A.weight j * s.im + (A.shift j).im := by simp
  rw [e]
  linarith [neg_abs_le (A.shift j).im]

theorem gamma_arg_ne_im (A : Archimedean) (j : Fin A.r) {s : ℂ} (hs : htop A < s.im) (n : ℕ) :
    (A.weight j : ℂ) * s + A.shift j ≠ -n := by
  intro hn
  have h := gamma_arg_im_pos A j hs
  rw [hn] at h
  simp at h

theorem factor_diff_im (A : Archimedean) {s : ℂ} (hs : htop A < s.im) :
    DifferentiableAt ℂ A.factor s := by
  unfold Archimedean.factor
  refine DifferentiableAt.mul ?_ (DifferentiableAt.fun_finsetProd fun j _ => ?_)
  · exact differentiableAt_id.const_cpow (.inl (by exact_mod_cast A.hQ.ne'))
  · exact (Complex.differentiableAt_Gamma _ (gamma_arg_ne_im A j hs)).comp s (by fun_prop)

theorem factor_ne_zero_im (A : Archimedean) {s : ℂ} (hs : htop A < s.im) : A.factor s ≠ 0 := by
  unfold Archimedean.factor
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast A.hQ.ne')))
    (Finset.prod_ne_zero_iff.mpr fun j _ => Complex.Gamma_ne_zero (gamma_arg_ne_im A j hs))

theorem xiR_diff_im (hC : Continuation a A m g) {s : ℂ} (hs : htop A < s.im) :
    DifferentiableAt ℂ (xiR A m g) s :=
  ((differentiableAt_id.pow m).mul (factor_diff_im A hs)).mul (hC.entire s)

theorem isOpen_im_gt (c : ℝ) : IsOpen {z : ℂ | c < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem xi_eq_xiR_im (hC : Continuation a A m g) {s : ℂ} (hs : htop A < s.im) :
    xi A m g s = xiR A m g s := by
  set Ω := {z : ℂ | htop A < z.im} with hΩdef
  have hΩ : IsOpen Ω := isOpen_im_gt _
  have hxi : AnalyticOnNhd ℂ (xi A m g) Ω := fun z _ => (xi_differentiable hC).analyticAt z
  have hR : AnalyticOnNhd ℂ (xiR A m g) Ω :=
    (DifferentiableOn.analyticOnNhd (fun z hz => (xiR_diff_im hC hz).differentiableWithinAt) hΩ)
  set z₀ : ℂ := 1 + ((htop A + 1 : ℝ) : ℂ) * I with hz₀
  have hz₀Ω : z₀ ∈ Ω := by
    show htop A < z₀.im
    simp [hz₀]
  have hev : xi A m g =ᶠ[𝓝 z₀] xiR A m g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0 : ℝ) < z₀.re by simp [hz₀])] with z hz
    exact xi_eq_of_re_pos hz
  exact hxi.eqOn_of_preconnected_of_eventuallyEq hR (convex_halfSpace_im_gt _).isPreconnected
    hz₀Ω hev hs

theorem prefac_analytic (A : Archimedean) (m : ℕ) {s : ℂ} (hs : htop A < s.im) :
    AnalyticAt ℂ (fun z => z ^ m * A.factor z) s := by
  refine DifferentiableOn.analyticAt (s := {z : ℂ | htop A < z.im})
    (fun z hz => ((differentiableAt_id.pow m).mul (factor_diff_im A hz)).differentiableWithinAt)
    ((isOpen_im_gt _).mem_nhds hs)

theorem prefac_ne_zero (A : Archimedean) (m : ℕ) {s : ℂ} (hs : htop A < s.im) :
    s ^ m * A.factor s ≠ 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith [htop_nonneg A]
  exact mul_ne_zero (pow_ne_zero _ hs0) (factor_ne_zero_im A hs)

theorem order_xi_im (hC : Continuation a A m g) {s : ℂ} (hs : htop A < s.im) :
    analyticOrderAt (xi A m g) s = analyticOrderAt g s := by
  have hev : xi A m g =ᶠ[𝓝 s] (fun z => z ^ m * A.factor z) * g := by
    filter_upwards [(isOpen_im_gt _).mem_nhds hs] with z hz
    rw [xi_eq_xiR_im hC hz]
    rfl
  rw [analyticOrderAt_congr hev,
    analyticOrderAt_mul (prefac_analytic A m hs) ((hC.entire).analyticAt s),
    ((prefac_analytic A m hs).analyticOrderAt_eq_zero).mpr (prefac_ne_zero A m hs), zero_add]

theorem orderNat_xi_im (hC : Continuation a A m g) {s : ℂ} (hs : htop A < s.im) :
    analyticOrderNatAt (xi A m g) s = analyticOrderNatAt g s := by
  unfold analyticOrderNatAt
  rw [order_xi_im hC hs]

theorem xi_zero_iff_im (hC : Continuation a A m g) {s : ℂ} (hs : htop A < s.im) :
    xi A m g s = 0 ↔ g s = 0 := by
  rw [xi_eq_xiR_im hC hs]
  unfold xiR
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h1
    · exact absurd h1 (prefac_ne_zero A m hs)
    · exact h1
  · intro h
    rw [h, mul_zero]

theorem xi_order_ne_top (hC : Continuation a A m g) (hE : GlobalEuler a) (s : ℂ) :
    analyticOrderAt (xi A m g) s ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ (xi A m g) univ := fun z _ => (xi_differentiable hC).analyticAt z
  have h2 : xi A m g 2 ≠ 0 := xi_ne_zero_of_one_lt hC hE (by norm_num)
  have h2' : analyticOrderAt (xi A m g) 2 ≠ ⊤ := by
    rw [((xi_differentiable hC).analyticAt 2).analyticOrderAt_eq_zero.mpr h2]
    exact ENat.zero_ne_top
  exact han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 2)
    (mem_univ s) h2'

theorem logDeriv_xi_symm (hC : Continuation a A m g) (s : ℂ) :
    logDeriv (xi A m g) s = -conj (logDeriv (xi A m g) (1 - conj s)) := by
  have hd := xi_differentiable hC
  have hev : xi A m g = fun z => A.root * conj (xi A m g (1 - conj z)) := funext (xi_equation hC)
  have h1 : HasDerivAt (fun w => xi A m g (1 - w)) (-(deriv (xi A m g) (1 - conj s))) (conj s) := by
    have := (hd (1 - conj s)).hasDerivAt.comp (conj s) ((hasDerivAt_id (conj s)).const_sub 1)
    simp only [mul_neg, mul_one] at this
    exact this
  have h2 := h1.conj_conj
  rw [conj_conj] at h2
  have h3 : HasDerivAt (fun z => A.root * conj (xi A m g (1 - conj z)))
      (A.root * conj (-(deriv (xi A m g) (1 - conj s)))) s := h2.const_mul A.root
  have hr : A.root ≠ 0 := by
    intro h
    have := A.hr
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [logDeriv_apply, logDeriv_apply]
  conv_lhs => rw [hev]
  rw [h3.deriv, map_neg, map_div₀]
  by_cases hv : conj (xi A m g (1 - conj s)) = 0
  · simp [hv]
  · field_simp

theorem logDeriv_xi_eq (hC : Continuation a A m g) {s : ℂ} (hs : 0 < s.re) (hg : g s ≠ 0) :
    logDeriv (xi A m g) s = m / s + logDeriv A.factor s + logDeriv g s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
  have hev : xi A m g =ᶠ[𝓝 s] xiR A m g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact xi_eq_of_re_pos hz
  have hfd := factor_differentiableAt A hs
  have hfn := factor_ne_zero A hs
  have hgd := hC.entire s
  rw [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hd : HasDerivAt (xiR A m g)
      (((m : ℂ) * s ^ (m - 1) * 1 * A.factor s + s ^ m * deriv A.factor s) * g s +
        s ^ m * A.factor s * deriv g s) s :=
    (((hasDerivAt_id s).pow m).mul hfd.hasDerivAt).mul hgd.hasDerivAt
  rw [hd.deriv, logDeriv_apply, logDeriv_apply]
  unfold xiR
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · rw [h0]
    simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
    field_simp
    ring

end Selberg.ZeroCount

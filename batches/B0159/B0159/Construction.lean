module

public import B0159.GammaQuotient
public import B0072.Construction
public import B0072.FactorDegree
public import B0095.Contour

@[expose] public section

noncomputable section

namespace B0159

open Complex Filter Topology B0072
open scoped ComplexConjugate ArithmeticFunction.zeta

structure AuxiliaryLFunction (n : ℕ) (lam : ℝ) where
  two_le : 2 ≤ n
  lam_pos : 0 < lam
  L : ℕ
  one_le : 1 ≤ L
  t : ℕ → ℝ
  Λ : ℂ → ℂ
  bound : ∀ p, p.Prime → |t p| ≤ 1
  entire : Differentiable ℂ Λ
  order : Selberg.FiniteOrder Λ
  series : ∀ s : ℂ, 1 < s.re →
    Λ s = gammaQuotient n lam L s * LSeries (Selberg.cmult fun p => (t p : ℂ)) s
  symm : ∀ s, Λ (1 - s) = Λ s
  real : ∀ s, Λ (conj s) = conj (Λ s)
  re_eq_half : ∀ s, Λ s = 0 → s.re = 1 / 2
  order_le_one : ∀ s, analyticOrderNatAt Λ s ≤ 1

theorem riemannXi_one : riemannXi 1 = 1 / 2 := by simp [riemannXi]

def powerGammaFactor (n : ℕ) (lam : ℝ) (L : ℕ) (hL : (0 : ℝ) < L) (hlam : 0 < lam) :
    GammaFactor where
  Q := L
  r := n
  lambda _ := lam
  mu _ := 0
  omega := 1
  Q_pos := hL
  lambda_pos _ := hlam
  mu_re_nonneg _ := by simp
  norm_omega := norm_one

namespace AuxiliaryLFunction

variable {n : ℕ} {lam : ℝ} (X : AuxiliaryLFunction n lam)

theorem L_pos : (0 : ℝ) < X.L := Nat.cast_pos.mpr (by have := X.one_le; omega)

def coeff : ArithmeticFunction ℂ := Selberg.cmult fun p => (X.t p : ℂ)

theorem coeff_norm (p : ℕ) (hp : p.Prime) : ‖((X.t p : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact X.bound p hp

theorem lSeriesSummable_coeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => X.coeff n) s :=
  LSeriesSummable_of_le_const_mul_rpow hs
    ⟨1, fun n _ => by simpa [coeff] using Selberg.cmult_norm_le X.coeff_norm n⟩

def function : ArithmeticFunction ℂ := (ζ : ArithmeticFunction ℂ) ^ 2 * X.coeff

def gammaFactor : GammaFactor := powerGammaFactor n lam X.L X.L_pos X.lam_pos

theorem gammaFactor_eval (s : ℂ) :
    X.gammaFactor.eval s = ((X.L : ℝ) : ℂ) ^ s * Gamma ((lam : ℂ) * s) ^ n := by
  change ((X.L : ℝ) : ℂ) ^ s * ∏ _j : Fin n, Gamma ((lam : ℂ) * s + 0) = _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_zero]

theorem gammaFactor_eval_ne_zero {s : ℂ} (hs : 0 < s.re) : X.gammaFactor.eval s ≠ 0 := by
  rw [gammaFactor_eval]
  exact mul_ne_zero (cpow_ofReal_ne_zero X.L_pos s)
    (pow_ne_zero _ (gamma_ofReal_mul_ne_zero X.lam_pos hs))

def continuation (s : ℂ) : ℂ :=
  (2 * (lam : ℂ) * riemannXi s) ^ 2 * X.Λ s * ((X.L : ℝ) : ℂ) ^ (-s) *
    ((Gamma ((lam : ℂ) * s + 1))⁻¹) ^ 2 * ((Gamma ((lam : ℂ) * s))⁻¹) ^ (n - 2)

include X in
theorem pow_eq_sq_mul (z : ℂ) : z ^ n = z ^ 2 * z ^ (n - 2) := by
  rw [← pow_add, Nat.add_sub_cancel' X.two_le]

theorem continuation_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.continuation s =
      (s - 1) ^ 2 * (completedRiemannZeta s ^ 2 * X.Λ s / X.gammaFactor.eval s) := by
  have h0 : s ≠ 0 := fun e => by rw [e] at hs; simp at hs
  have ha : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr X.lam_pos.ne'
  have has : (lam : ℂ) * s ≠ 0 := mul_ne_zero ha h0
  have hg := gamma_ofReal_mul_ne_zero X.lam_pos hs
  have hq := cpow_ofReal_ne_zero X.L_pos s
  rw [continuation, gammaFactor_eval, Complex.Gamma_add_one _ has, cpow_neg,
    show 2 * (lam : ℂ) * riemannXi s = (lam : ℂ) * (2 * riemannXi s) by ring,
    two_mul_riemannXi h0 h1, pow_eq_sq_mul X (Gamma ((lam : ℂ) * s))]
  field_simp
  rw [mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ hg, one_pow, mul_one]

theorem continuation_div {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.continuation s / (s - 1) ^ 2 =
      completedRiemannZeta s ^ 2 * X.Λ s / X.gammaFactor.eval s := by
  rw [X.continuation_eq hs h1, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h1))]

theorem eval_mul_continuation_div {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.gammaFactor.eval s * (X.continuation s / (s - 1) ^ 2) =
      completedRiemannZeta s ^ 2 * X.Λ s := by
  rw [X.continuation_div hs h1]
  field_simp [X.gammaFactor_eval_ne_zero hs]

theorem continuation_eq_mul {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.continuation s =
      riemannZeta s ^ 2 * ((s - 1) ^ 2 * X.Λ s / gammaQuotient n lam X.L s) := by
  have hR := Gammaℝ_ne_zero_of_re_pos hs
  have hg := gamma_ofReal_mul_ne_zero X.lam_pos hs
  have hq := cpow_ofReal_ne_zero X.L_pos s
  rw [X.continuation_eq hs h1, gammaFactor_eval, ← riemannZeta_mul_Gammaℝ hs, gammaQuotient]
  field_simp

theorem lSeriesHasSum_function {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => X.function n) s (X.continuation s / (s - 1) ^ 2) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_re_ne hs.ne')
  have hR := gammaQuotient_ne_zero (n := n) X.L_pos X.lam_pos hs0
  have e : X.continuation s / (s - 1) ^ 2 =
      riemannZeta s ^ 2 * LSeries (fun n => X.coeff n) s := by
    rw [X.continuation_eq_mul hs0 (sub_ne_zero.mp hs1), X.series s hs, coeff]
    field_simp
  rw [e]
  exact ArithmeticFunction.LSeriesHasSum_mul (lSeriesHasSum_zeta_pow 2 hs)
    (X.lSeriesSummable_coeff hs).LSeriesHasSum

theorem functional_equation {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    X.gammaFactor.eval s * (X.continuation s / (s - 1) ^ 2) =
      X.gammaFactor.omega * conj (X.gammaFactor.eval (1 - conj s) *
        (X.continuation (1 - conj s) / (1 - conj s - 1) ^ 2)) := by
  rw [X.eval_mul_continuation_div h0 (ne_one_of_re_ne h1.ne),
    X.eval_mul_continuation_div (re_one_sub_conj_pos h1) (one_sub_conj_ne_one h0),
    completedRiemannZeta_one_sub, X.symm, completedRiemannZeta_conj, X.real]
  change _ = (1 : ℂ) * _
  rw [one_mul, map_mul, map_pow, conj_conj, conj_conj]

theorem differentiable_continuation : Differentiable ℂ X.continuation := by
  have h0 : Differentiable ℂ fun s : ℂ => (Gamma ((lam : ℂ) * s))⁻¹ := by
    simpa using Selberg.differentiable_inv_gamma (lam : ℂ) 0
  unfold continuation
  exact (((((differentiable_const _).mul differentiable_riemannXi).pow 2).mul X.entire).mul
    (Selberg.differentiable_cpow_neg X.L_pos)).mul
      ((Selberg.differentiable_inv_gamma (lam : ℂ) 1).pow 2) |>.mul (h0.pow (n - 2))

theorem finiteOrder_continuation : FiniteOrder X.continuation := by
  rw [finiteOrder_iff]
  have h₁ : Selberg.FiniteOrder fun s => (2 * (lam : ℂ) * riemannXi s) ^ 2 :=
    (quadraticGrowth_pow ((Selberg.qg_const _).mul quadraticGrowth_riemannXi) 2).finiteOrder
  have h₂ : Selberg.FiniteOrder fun s => ((Gamma ((lam : ℂ) * s + 1))⁻¹) ^ 2 :=
    (quadraticGrowth_pow (Selberg.qg_affine Selberg.reciprocal_gamma_growth _ 1) 2).finiteOrder
  have h₃ : Selberg.FiniteOrder fun s => ((Gamma ((lam : ℂ) * s + 0))⁻¹) ^ (n - 2) :=
    (quadraticGrowth_pow (Selberg.qg_affine Selberg.reciprocal_gamma_growth _ 0)
      (n - 2)).finiteOrder
  have h := (((h₁.mul X.order).mul (Selberg.finiteOrder_cpow_neg X.L_pos)).mul h₂).mul h₃
  unfold continuation
  simpa only [add_zero] using h

theorem hasFunctionalEquation :
    HasFunctionalEquation X.function X.gammaFactor 2 X.continuation :=
  ⟨X.differentiable_continuation, X.finiteOrder_continuation,
    fun _ hs => X.lSeriesHasSum_function hs, fun _ h0 h1 => X.functional_equation h0 h1⟩

theorem selbergClass_function : SelbergClass X.function := by
  obtain ⟨hz₁, hz₂, hz₃, -⟩ := selbergClass_zeta_pow 2
  have hc := X.coeff_norm
  refine (selbergClass_iff _).mpr ⟨?_, hz₂.mul (Selberg.cmult_ramanujan hc),
    hz₃.mul (Selberg.globalEuler_of_local (Selberg.cmult_mult _) (Selberg.cmult_ramanujan hc)
      (Selberg.cmult_euler hc)) ?_, X.gammaFactor.toArchimedean, 2, X.continuation,
    (hasFunctionalEquation_iff _ _ _ _).mp X.hasFunctionalEquation⟩
  · rw [function, ArithmeticFunction.mul_apply_one, hz₁, coeff, Selberg.cmult_one, one_mul]
  · intro s hs
    rw [(ArithmeticFunction.LSeriesHasSum_mul (lSeriesHasSum_zeta_pow 2 hs)
      (X.lSeriesSummable_coeff hs).LSeriesHasSum).LSeries_eq,
      (lSeriesHasSum_zeta_pow 2 hs).LSeries_eq]

theorem im_mul_eq_zero {f g : ArithmeticFunction ℂ} (hf : ∀ k, (f k).im = 0)
    (hg : ∀ k, (g k).im = 0) (k : ℕ) : ((f * g) k).im = 0 := by
  rw [ArithmeticFunction.mul_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [mul_im, hf, hg, mul_zero, zero_mul, add_zero]

theorem im_zeta_eq_zero (k : ℕ) : ((ζ : ArithmeticFunction ℂ) k).im = 0 := by
  rw [ArithmeticFunction.natCoe_apply]
  exact natCast_im _

theorem im_coeff_eq_zero (k : ℕ) : (X.coeff k).im = 0 := by
  by_cases hk : k = 0
  · rw [hk, ArithmeticFunction.map_zero, zero_im]
  · rw [coeff, Selberg.cmult_apply hk, Finsupp.prod]
    have e : (∏ p ∈ k.factorization.support, ((X.t p : ℝ) : ℂ) ^ k.factorization p) =
        ((∏ p ∈ k.factorization.support, X.t p ^ k.factorization p : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [e, ofReal_im]

theorem function_im (k : ℕ) : (X.function k).im = 0 := by
  rw [function, sq]
  exact im_mul_eq_zero (im_mul_eq_zero im_zeta_eq_zero im_zeta_eq_zero) X.im_coeff_eq_zero k

theorem gammaFactor_degree : X.gammaFactor.degree = 2 * n * lam := by
  change 2 * ∑ _j : Fin n, lam = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem function_ne_one : X.function ≠ 1 := by
  intro h
  have hd := degree_eq X.selbergClass_function X.hasFunctionalEquation
  rw [h, degree_one, gammaFactor_degree] at hd
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := X.two_le; omega : 0 < n)
  have := X.lam_pos
  have : 0 < 2 * n * lam := by positivity
  linarith

theorem continuation_one_ne_zero : X.continuation 1 ≠ 0 := by
  have hΛ : X.Λ 1 ≠ 0 := fun h => by have := X.re_eq_half 1 h; norm_num at this
  have hl : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr X.lam_pos.ne'
  have h1 : 0 < ((lam : ℂ) * 1 + 1).re := by simp; linarith [X.lam_pos]
  have h2 : 0 < ((lam : ℂ) * 1).re := by simpa using X.lam_pos
  unfold continuation
  rw [riemannXi_one]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hΛ) ?_) ?_) ?_
  · exact pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero hl) (by norm_num))
  · exact cpow_ne_zero_iff.mpr (.inl (ofReal_ne_zero.mpr X.L_pos.ne'))
  · exact pow_ne_zero _ (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos h1))
  · exact pow_ne_zero _ (inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos h2))

theorem analyticAt_sub_one_sq_div {ρ : ℂ} (hre : 0 < ρ.re) :
    AnalyticAt ℂ (fun s => (s - 1) ^ 2 / gammaQuotient n lam X.L s) ρ := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (fun s => (s - 1) ^ 2 / gammaQuotient n lam X.L s)
      {s | 0 < s.re} := fun s hs =>
    (((differentiableAt_id.sub_const 1).pow 2).div
      (differentiableAt_gammaQuotient X.L_pos X.lam_pos hs)
        (gammaQuotient_ne_zero X.L_pos X.lam_pos hs)).differentiableWithinAt
  exact hd.analyticAt (hU.mem_nhds hre)

theorem analyticOrderAt_continuation {ρ : ℂ} (hre : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderAt X.continuation ρ =
      2 • analyticOrderAt riemannZeta ρ + analyticOrderAt X.Λ ρ := by
  set u : ℂ → ℂ := fun s => (s - 1) ^ 2 / gammaQuotient n lam X.L s with hu
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hua : AnalyticAt ℂ u ρ := X.analyticAt_sub_one_sq_div hre
  have hu0 : u ρ ≠ 0 := div_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hρ1))
    (gammaQuotient_ne_zero X.L_pos X.lam_pos hre)
  have hz : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr hρ1)
  have he : X.continuation =ᶠ[𝓝 ρ] riemannZeta ^ 2 * (X.Λ * u) := by
    filter_upwards [hU.mem_nhds hre, eventually_ne_nhds hρ1] with s hs hs1
    rw [X.continuation_eq_mul hs hs1]
    simp only [Pi.mul_apply, Pi.pow_apply, hu]
    ring
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (hz.pow 2) ((X.entire.analyticAt ρ).mul hua),
    analyticOrderAt_pow hz, analyticOrderAt_mul (X.entire.analyticAt ρ) hua,
    hua.analyticOrderAt_eq_zero.2 hu0, add_zero]

theorem analyticOrderNatAt_continuation {ρ : ℂ} (hre : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt X.continuation ρ =
      2 * analyticOrderNatAt riemannZeta ρ + analyticOrderNatAt X.Λ ρ := by
  have hord := X.analyticOrderAt_continuation hre hρ1
  have htop := analyticOrderAt_ne_top X.selbergClass_function X.hasFunctionalEquation ρ
  rw [hord] at htop
  have h₁ : 2 • analyticOrderAt riemannZeta ρ ≠ ⊤ := fun h => htop (by rw [h, top_add])
  have h₂ : analyticOrderAt X.Λ ρ ≠ ⊤ := fun h => htop (by rw [h, add_top])
  simp only [analyticOrderNatAt]
  rw [hord, ENat.toNat_add h₁ h₂, nsmul_eq_mul, ENat.toNat_mul]
  simp

theorem continuation_eq_zero_iff {s : ℂ} (hs : s.re < 0) :
    X.continuation s = 0 ↔ ∃ j : ℕ, 0 < j ∧ s = ((-((j : ℝ) / lam)) : ℝ) := by
  rw [eq_zero_iff_of_re_neg X.selbergClass_function X.hasFunctionalEquation hs]
  have hl : (lam : ℂ) ≠ 0 := ofReal_ne_zero.mpr X.lam_pos.ne'
  constructor
  · rintro ⟨_, j, hj⟩
    change (lam : ℂ) * s + 0 = -j at hj
    rw [add_zero] at hj
    have e : s = -(j : ℂ) / lam := by
      rw [eq_div_iff hl, mul_comm]
      exact hj
    refine ⟨j, Nat.pos_of_ne_zero fun h0 => ?_, by rw [e]; push_cast; ring⟩
    rw [h0, Nat.cast_zero, neg_zero, zero_div] at e
    rw [e] at hs
    simp at hs
  · rintro ⟨j, -, rfl⟩
    refine ⟨⟨0, show 0 < n by have := X.two_le; omega⟩, j, ?_⟩
    change (lam : ℂ) * (((-((j : ℝ) / lam)) : ℝ) : ℂ) + 0 = -j
    have e : (lam : ℂ) * (((-((j : ℝ) / lam)) : ℝ) : ℂ) = -j := by
      push_cast
      field_simp
    rw [e, add_zero]

theorem re_eq_half_of_continuation_eq_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hs : X.continuation s = 0) : s.re = 1 / 2 := by
  have hs1 : s ≠ 1 := ne_one_of_re_ne h1.ne
  rw [X.continuation_eq_mul h0 hs1] at hs
  rcases mul_eq_zero.mp hs with h | h
  · exact B0095.re_eq_half_of_strip ((pow_eq_zero_iff two_ne_zero).mp h) h0 h1
  · rcases div_eq_zero_iff.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).mp h) (sub_ne_zero.mpr hs1)
      · exact X.re_eq_half s h
    · exact absurd h (gammaQuotient_ne_zero X.L_pos X.lam_pos h0)

theorem function_ne_zeta (h3 : 1 < n * lam) : X.function ≠ (ζ : ArithmeticFunction ℂ) := by
  intro h
  have hd := degree_eq X.selbergClass_function X.hasFunctionalEquation
  have hz := degree_eq selbergClass_zeta (hasFunctionalEquation_of_continuation zeta_continuation)
  rw [h, hz, gammaFactor_degree] at hd
  have h1 : (GammaFactor.ofArchimedean zetaGammaFactor).degree = 1 := zetaGammaFactor_degree
  rw [h1] at hd
  linarith

theorem xi_eq : Selberg.Explicit.xi X.gammaFactor.toArchimedean 2 X.continuation =
    fun s => (2 * riemannXi s) ^ 2 * X.Λ s := by
  have hC := (hasFunctionalEquation_iff _ _ _ _).mp X.hasFunctionalEquation
  refine Selberg.entire_identity (Selberg.Explicit.xi_differentiable hC)
    (((differentiable_const _).mul differentiable_riemannXi).pow 2 |>.mul X.entire) (z := 2) ?_
  have hU : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hU] with s hs
  have hs0 : 0 < s.re := by linarith
  have h0 : s ≠ 0 := fun e => by rw [e] at hs0; simp at hs0
  have h1 : s ≠ 1 := ne_one_of_re_ne hs.ne'
  rw [Selberg.Explicit.xi_eq_of_re_pos hs0, Selberg.Explicit.xiR, X.continuation_eq hs0 h1]
  change s ^ 2 * X.gammaFactor.eval s * _ = _
  rw [two_mul_riemannXi h0 h1]
  field_simp [X.gammaFactor_eval_ne_zero hs0]

end AuxiliaryLFunction

end B0159

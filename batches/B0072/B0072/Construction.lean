module

public import B0072.Completion
public import B0072.Orders
public import B0072.TrivialZeros
public import B0072.Zeta
public import SelbergOrthogonality.Scale

@[expose] public section

noncomputable section

namespace B0072

open Complex Filter Topology
open scoped ComplexConjugate ArithmeticFunction.zeta

def riemannXi (s : ℂ) : ℂ := (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  have := differentiable_completedZeta₀
  unfold riemannXi
  fun_prop

theorem two_mul_riemannXi {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    2 * riemannXi s = s * (s - 1) * completedRiemannZeta s := by
  have h1' : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [completedRiemannZeta_eq, riemannXi]
  field_simp
  ring

theorem quadraticGrowth_riemannXi : Selberg.QuadraticGrowth riemannXi := by
  have := (Selberg.qg_add ((quadraticGrowth_id.mul
    (Selberg.qg_add quadraticGrowth_id (Selberg.qg_const (-1)))).mul
      quadraticGrowth_completedRiemannZeta₀) (Selberg.qg_const 1)).mul
        (Selberg.qg_const (1 / 2))
  convert this using 1
  funext s
  simp only [riemannXi]
  ring_nf

theorem lSeriesHasSum_zeta_pow (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun k => ((ζ : ArithmeticFunction ℂ) ^ n) k) s (riemannZeta s ^ n) := by
  induction n with
  | zero => simpa using Selberg.unit_series s
  | succ n ih =>
    have hz := lSeriesHasSum_zeta hs
    rw [zetaMulSubOne_div (ne_one_of_re_ne hs.ne')] at hz
    rw [pow_succ, pow_succ]
    exact ArithmeticFunction.LSeriesHasSum_mul ih hz

theorem selbergClass_zeta_pow (n : ℕ) : Selberg.SelbergClass ((ζ : ArithmeticFunction ℂ) ^ n) := by
  induction n with
  | zero => simpa using Selberg.SelbergClass.one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul ((selbergClass_iff _).mp selbergClass_zeta)

namespace AuxiliaryLFunction

variable (X : AuxiliaryLFunction)

theorem L_pos : (0 : ℝ) < X.L := Nat.cast_pos.mpr (by have := X.one_le; omega)

def coeff : ArithmeticFunction ℂ := Selberg.cmult fun p => (X.t p : ℂ)

theorem coeff_norm (p : ℕ) (hp : p.Prime) : ‖((X.t p : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact X.bound p hp

theorem lSeriesSummable_coeff {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => X.coeff n) s :=
  LSeriesSummable_of_le_const_mul_rpow hs
    ⟨1, fun n _ => by simpa [coeff] using Selberg.cmult_norm_le X.coeff_norm n⟩

def function : ArithmeticFunction ℂ := (ζ : ArithmeticFunction ℂ) ^ 128 * X.coeff

def gammaFactor : GammaFactor where
  Q := X.L
  r := 128
  lambda _ := 1 / √2
  mu _ := 0
  omega := 1
  Q_pos := X.L_pos
  lambda_pos _ := inv_sqrt_two_pos
  mu_re_nonneg _ := by simp
  norm_omega := norm_one

theorem gammaFactor_eval (s : ℂ) :
    X.gammaFactor.eval s = ((X.L : ℝ) : ℂ) ^ s * Gamma (((1 / √2 : ℝ) : ℂ) * s) ^ 128 := by
  change ((X.L : ℝ) : ℂ) ^ s * ∏ _j : Fin 128, Gamma (((1 / √2 : ℝ) : ℂ) * s + 0) = _
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_zero]

theorem gammaFactor_eval_ne_zero {s : ℂ} (hs : 0 < s.re) : X.gammaFactor.eval s ≠ 0 := by
  rw [gammaFactor_eval]
  exact mul_ne_zero (cpow_ofReal_ne_zero X.L_pos s)
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos (re_inv_sqrt_two_mul_pos hs)))

def continuation (s : ℂ) : ℂ :=
  (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s) ^ 128 * X.Λ s * ((X.L : ℝ) : ℂ) ^ (-s) *
    ((Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹) ^ 128

theorem continuation_eq {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.continuation s =
      (s - 1) ^ 128 * (completedRiemannZeta s ^ 128 * X.Λ s / X.gammaFactor.eval s) := by
  have h0 : s ≠ 0 := fun e => by rw [e, zero_re] at hs; exact lt_irrefl _ hs
  have ha : ((1 / √2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr inv_sqrt_two_pos.ne'
  have has : ((1 / √2 : ℝ) : ℂ) * s ≠ 0 := mul_ne_zero ha h0
  have hg : Gamma (((1 / √2 : ℝ) : ℂ) * s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (re_inv_sqrt_two_mul_pos hs)
  have hq := cpow_ofReal_ne_zero X.L_pos s
  rw [continuation, gammaFactor_eval, Complex.Gamma_add_one _ has, cpow_neg,
    show 2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s = ((1 / √2 : ℝ) : ℂ) * (2 * riemannXi s) by ring,
    two_mul_riemannXi h0 h1]
  field_simp

theorem continuation_div {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.continuation s / (s - 1) ^ 128 =
      completedRiemannZeta s ^ 128 * X.Λ s / X.gammaFactor.eval s := by
  rw [X.continuation_eq hs h1, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h1))]

theorem eval_mul_continuation_div {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.gammaFactor.eval s * (X.continuation s / (s - 1) ^ 128) =
      completedRiemannZeta s ^ 128 * X.Λ s := by
  rw [X.continuation_div hs h1]
  field_simp [X.gammaFactor_eval_ne_zero hs]

theorem continuation_eq_mul {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    X.continuation s = riemannZeta s ^ 128 * ((s - 1) ^ 128 * X.Λ s / gammaRatio X.L s) := by
  have hR := Gammaℝ_ne_zero_of_re_pos hs
  have hg : Gamma (((1 / √2 : ℝ) : ℂ) * s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (re_inv_sqrt_two_mul_pos hs)
  have hq := cpow_ofReal_ne_zero X.L_pos s
  rw [X.continuation_eq hs h1, gammaFactor_eval, ← riemannZeta_mul_Gammaℝ hs, gammaRatio]
  field_simp

theorem lSeriesHasSum_function {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n => X.function n) s (X.continuation s / (s - 1) ^ 128) := by
  have hs0 : 0 < s.re := by linarith
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (ne_one_of_re_ne hs.ne')
  have hR := gammaRatio_ne_zero X.L_pos hs0
  have e : X.continuation s / (s - 1) ^ 128 =
      riemannZeta s ^ 128 * LSeries (fun n => X.coeff n) s := by
    rw [X.continuation_eq_mul hs0 (sub_ne_zero.mp hs1), X.series s hs, coeff]
    field_simp
  rw [e]
  exact ArithmeticFunction.LSeriesHasSum_mul (lSeriesHasSum_zeta_pow 128 hs)
    (X.lSeriesSummable_coeff hs).LSeriesHasSum

theorem functional_equation {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    X.gammaFactor.eval s * (X.continuation s / (s - 1) ^ 128) =
      X.gammaFactor.omega * conj (X.gammaFactor.eval (1 - conj s) *
        (X.continuation (1 - conj s) / (1 - conj s - 1) ^ 128)) := by
  rw [X.eval_mul_continuation_div h0 (ne_one_of_re_ne h1.ne),
    X.eval_mul_continuation_div (re_one_sub_conj_pos h1) (one_sub_conj_ne_one h0),
    completedRiemannZeta_one_sub, X.symm, completedRiemannZeta_conj, X.real]
  change _ = (1 : ℂ) * _
  rw [one_mul, map_mul, map_pow, conj_conj, conj_conj]

theorem differentiable_continuation : Differentiable ℂ X.continuation :=
  (((((differentiable_const _).mul differentiable_riemannXi).pow 128).mul X.entire).mul
    (Selberg.differentiable_cpow_neg X.L_pos)).mul
      ((Selberg.differentiable_inv_gamma (((1 / √2 : ℝ) : ℂ)) 1).pow 128)

theorem finiteOrder_continuation : FiniteOrder X.continuation := by
  rw [finiteOrder_iff]
  have h₁ : Selberg.FiniteOrder fun s => (2 * ((1 / √2 : ℝ) : ℂ) * riemannXi s) ^ 128 :=
    (quadraticGrowth_pow ((Selberg.qg_const _).mul quadraticGrowth_riemannXi) 128).finiteOrder
  have h₂ : Selberg.FiniteOrder fun s => ((Gamma (((1 / √2 : ℝ) : ℂ) * s + 1))⁻¹) ^ 128 :=
    (quadraticGrowth_pow (Selberg.qg_affine Selberg.reciprocal_gamma_growth _ 1) 128).finiteOrder
  exact ((h₁.mul X.order).mul (Selberg.finiteOrder_cpow_neg X.L_pos)).mul h₂

theorem hasFunctionalEquation :
    HasFunctionalEquation X.function X.gammaFactor 128 X.continuation :=
  ⟨X.differentiable_continuation, X.finiteOrder_continuation,
    fun _ hs => X.lSeriesHasSum_function hs, fun _ h0 h1 => X.functional_equation h0 h1⟩

theorem selbergClass_function : SelbergClass X.function := by
  obtain ⟨hz₁, hz₂, hz₃, -⟩ := selbergClass_zeta_pow 128
  have hc := X.coeff_norm
  refine (selbergClass_iff _).mpr ⟨?_, hz₂.mul (Selberg.cmult_ramanujan hc),
    hz₃.mul (Selberg.globalEuler_of_local (Selberg.cmult_mult _) (Selberg.cmult_ramanujan hc)
      (Selberg.cmult_euler hc)) ?_, X.gammaFactor.toArchimedean, 128, X.continuation,
    (hasFunctionalEquation_iff _ _ _ _).mp X.hasFunctionalEquation⟩
  · rw [function, ArithmeticFunction.mul_apply_one, hz₁, coeff, Selberg.cmult_one, one_mul]
  · intro s hs
    rw [(ArithmeticFunction.LSeriesHasSum_mul (lSeriesHasSum_zeta_pow 128 hs)
      (X.lSeriesSummable_coeff hs).LSeriesHasSum).LSeries_eq,
      (lSeriesHasSum_zeta_pow 128 hs).LSeries_eq]

theorem le_analyticOrderNatAt {ρ : ℂ} (hre : 0 < ρ.re) (hre1 : ρ.re < 1) :
    128 * analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt X.continuation ρ := by
  have hρ1 : ρ ≠ 1 := ne_one_of_re_ne hre1.ne
  set k : ℂ → ℂ := fun s => (s - 1) ^ 128 * X.Λ s / gammaRatio X.L s with hk
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  have hka : AnalyticAt ℂ k ρ := by
    have hd : DifferentiableOn ℂ k {s | 0 < s.re} := fun s hs =>
      ((((differentiableAt_id.sub_const 1).pow 128).mul (X.entire s)).div
        (differentiableAt_gammaRatio X.L_pos hs)
          (gammaRatio_ne_zero X.L_pos hs)).differentiableWithinAt
    exact hd.analyticAt (hU.mem_nhds hre)
  have hz : AnalyticAt ℂ riemannZeta ρ :=
    analyticOn_riemannZeta ρ (Set.mem_compl_singleton_iff.mpr hρ1)
  have he : X.continuation =ᶠ[𝓝 ρ] riemannZeta ^ 128 * k := by
    filter_upwards [hU.mem_nhds hre, eventually_ne_nhds hρ1] with s hs hs1
    exact X.continuation_eq_mul hs hs1
  have hord : analyticOrderAt X.continuation ρ =
      128 • analyticOrderAt riemannZeta ρ + analyticOrderAt k ρ := by
    rw [analyticOrderAt_congr he, analyticOrderAt_mul (hz.pow 128) hka, analyticOrderAt_pow hz]
  have htop := analyticOrderAt_ne_top X.selbergClass_function X.hasFunctionalEquation ρ
  rw [hord] at htop
  have h₁ : 128 • analyticOrderAt riemannZeta ρ ≠ ⊤ := fun h => htop (by rw [h, top_add])
  have h₂ : analyticOrderAt k ρ ≠ ⊤ := fun h => htop (by rw [h, add_top])
  simp only [analyticOrderNatAt]
  rw [hord, ENat.toNat_add h₁ h₂, nsmul_eq_mul, ENat.toNat_mul]
  simp

theorem continuation_eq_zero_iff {s : ℂ} (hs : s.re < 0) :
    X.continuation s = 0 ↔ ∃ n : ℕ, 0 < n ∧ s = ((-(n * √2) : ℝ) : ℂ) := by
  rw [eq_zero_iff_of_re_neg X.selbergClass_function X.hasFunctionalEquation hs]
  have hsq : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  constructor
  · rintro ⟨_, n, hn⟩
    change ((1 / √2 : ℝ) : ℂ) * s + 0 = -n at hn
    have e : s = -(n : ℂ) * √2 := by
      rw [add_zero] at hn
      have h2 : s = √2 * (((1 / √2 : ℝ) : ℂ) * s) := by
        push_cast
        field_simp
      rw [h2, hn]
      ring
    refine ⟨n, Nat.pos_of_ne_zero fun h0 => ?_, by rw [e]; push_cast; ring⟩
    rw [h0, Nat.cast_zero, neg_zero, zero_mul] at e
    rw [e, zero_re] at hs
    exact lt_irrefl _ hs
  · rintro ⟨n, -, rfl⟩
    refine ⟨⟨0, show 0 < 128 by norm_num⟩, n, ?_⟩
    change ((1 / √2 : ℝ) : ℂ) * (((-(n * √2)) : ℝ) : ℂ) + 0 = -n
    push_cast
    field_simp
    ring

end AuxiliaryLFunction

theorem selberg_function_with_zeta_zeros : Statements.SelbergFunctionWithZetaZeros := by
  obtain ⟨X⟩ := nonempty_auxiliaryLFunction
  exact ⟨X.function, X.gammaFactor, X.continuation, X.selbergClass_function, rfl,
    fun _ => ⟨rfl, rfl⟩, rfl, X.hasFunctionalEquation,
    fun _ _ h1 h2 => X.le_analyticOrderNatAt h1 h2,
    fun _ hs => X.continuation_eq_zero_iff hs⟩

end B0072

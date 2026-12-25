module

public import B0123.CriticalStrip
public import B0123.BoundaryValues
public import B0123.GammaPhase

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology B0072
open scoped ComplexConjugate

theorem mul_conj_eq_of_eq_mul_conj {P P' ω ω' : ℂ} (hP : P = ω * conj P)
    (hP' : P' = ω' * conj P') : P * conj P' = ω * conj ω' * conj (P * conj P') := by
  have e1 : conj P' = conj ω' * P' := by
    nth_rewrite 1 [hP']
    rw [map_mul, Complex.conj_conj]
  rw [map_mul, Complex.conj_conj, e1]
  nth_rewrite 1 [hP]
  ring

theorem mul_conj_self_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  norm_num

theorem sq_eq_of_eq_mul_conj {Q μ c E : ℂ} {R : ℝ} (hR : R ≠ 0) (hc : ‖c‖ = 1) (hE : ‖E‖ = 1)
    (hQ : Q = μ * conj Q) (hQR : Q = R * (c * E)) : E ^ 2 = μ * conj c ^ 2 := by
  have hcc := mul_conj_self_of_norm_eq_one hc
  have hEE := mul_conj_self_of_norm_eq_one hE
  rw [hQR, map_mul, map_mul, Complex.conj_ofReal] at hQ
  have h1 : c * E = μ * (conj c * conj E) := by
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr hR)
    linear_combination hQ
  have h2 : (c * E) ^ 2 = μ := by
    calc (c * E) ^ 2 = (c * E) * (μ * (conj c * conj E)) := by rw [sq, ← h1]
      _ = μ * ((c * conj c) * (E * conj E)) := by ring
      _ = μ := by rw [hcc, hEE]; ring
  calc E ^ 2 = (c * conj c) ^ 2 * E ^ 2 := by rw [hcc]; ring
    _ = conj c ^ 2 * (c * E) ^ 2 := by ring
    _ = μ * conj c ^ 2 := by rw [h2]; ring

variable {a b : ArithmeticFunction ℂ} {G G' : GammaFactor} {m m' : ℕ} {g h : ℂ → ℂ}

theorem mul_pow_eq_exp_mul (Ea : EulerLogCoefficients a) (Eb : EulerLogCoefficients b)
    (hsa : SelbergClass a) (hsb : SelbergClass b) (hfa : HasFunctionalEquation a G m g)
    (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε)
    (s : ℂ) (hs : 1 / 2 < s.re) :
    g s * (s - 1) ^ m' = cexp (logQuotient Ea Eb s) * (h s * (s - 1) ^ m) := by
  rw [eq_exp_logQuotient_mul Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1
    (SelbergClass.isMultiplicative hsa) (SelbergClass.isMultiplicative hsb) hH hfa.1 hfb.1
    hfa.2.2.1 hfb.2.2.1 hs]
  ring

theorem mul_pow_ne_zero_of_one_lt (hsb : SelbergClass b) (hfb : HasFunctionalEquation b G' m' h)
    (s : ℂ) (hs : 1 < s.re) : h s * (s - 1) ^ m ≠ 0 := by
  refine mul_ne_zero (((hasFunctionalEquation_iff b G' m' h).mp hfb).ne_zero_right
    ((hasEulerProduct_iff b).mp hsb.2.2.1) hs) (pow_ne_zero _ fun e => ?_)
  have := congrArg Complex.re e
  simp only [sub_re, one_re, zero_re] at this
  linarith

theorem criticalPoint_sub_one_ne_zero (t : ℝ) : criticalPoint t - 1 ≠ 0 := fun e => by
  have := congrArg Complex.re e
  norm_num [criticalPoint] at this

theorem exists_exp_boundaryValue_add_gammaPhase (Ea : EulerLogCoefficients a)
    (Eb : EulerLogCoefficients b) (hsa : SelbergClass a) (hsb : SelbergClass b)
    (hfa : HasFunctionalEquation a G m g) (hfb : HasFunctionalEquation b G' m' h)
    (hH : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → primeDiscrepancy a b x ≤ C * x ^ ε) :
    ∃ w : ℂ, ∀ t : ℝ, g (criticalPoint t) ≠ 0 → h (criticalPoint t) ≠ 0 →
      cexp (((2 * (boundaryValue (logQuotient Ea Eb) t +
        (gammaPhase G t - gammaPhase G' t))) : ℝ) * I) = w := by
  obtain ⟨κ, hκ1, hκ⟩ := eval_line_eq G
  obtain ⟨κ', hκ1', hκ'⟩ := eval_line_eq G'
  refine ⟨G.omega * conj G'.omega * (conj κ * κ') ^ 2, fun t hgt hht => ?_⟩
  have hl := differentiableOn_logQuotient Ea Eb hsa.2.1 hsb.2.1 hsa.1 hsb.1 hH
  have hne1 := criticalPoint_sub_one_ne_zero t
  have hAt : g (criticalPoint t) * (criticalPoint t - 1) ^ m' ≠ 0 :=
    mul_ne_zero hgt (pow_ne_zero _ hne1)
  have hBt : h (criticalPoint t) * (criticalPoint t - 1) ^ m ≠ 0 :=
    mul_ne_zero hht (pow_ne_zero _ hne1)
  have hZ := div_eq_norm_mul_exp_boundaryValue (ℓ := logQuotient Ea Eb)
    (A := fun s => g s * (s - 1) ^ m') (B := fun s => h s * (s - 1) ^ m) hl
    (hfa.1.mul (by fun_prop)) (hfb.1.mul (by fun_prop))
    (mul_pow_eq_exp_mul Ea Eb hsa hsb hfa hfb hH) (mul_pow_ne_zero_of_one_lt hsb hfb) hAt hBt
  beta_reduce at hZ
  set ρ := criticalPoint t with hρ
  set u := boundaryValue (logQuotient Ea Eb) t with hu
  set X := g ρ / (ρ - 1) ^ m with hX
  set Y := h ρ / (ρ - 1) ^ m' with hY
  set Z := g ρ * (ρ - 1) ^ m' / (h ρ * (ρ - 1) ^ m) with hZdef
  have hY0 : Y ≠ 0 := div_ne_zero hht (pow_ne_zero _ hne1)
  have hZ0 : Z ≠ 0 := div_ne_zero hAt hBt
  have hXZ : X = (‖Z‖ : ℂ) * cexp (u * I) * Y := by
    rw [← hZ, hX, hY, hZdef]
    field_simp
  have hre : (0 : ℝ) < ρ.re ∧ ρ.re < 1 := by
    rw [hρ, criticalPoint_re]
    norm_num
  have e : 1 - conj ρ = ρ := one_sub_conj_criticalPoint t
  have hPa := hfa.2.2.2 ρ hre.1 hre.2
  have hPb := hfb.2.2.2 ρ hre.1 hre.2
  rw [e] at hPa hPb
  have hQ := mul_conj_eq_of_eq_mul_conj hPa hPb
  have hγ : G.eval ρ = (‖G.eval ρ‖ : ℂ) * κ * cexp (gammaPhase G t * I) := hκ t
  have hγ' : G'.eval ρ = (‖G'.eval ρ‖ : ℂ) * κ' * cexp (gammaPhase G' t * I) := hκ' t
  have hG0 : G.eval ρ ≠ 0 := Selberg.Explicit.factor_ne_zero G.toArchimedean (re_line_pos t)
  have hG0' : G'.eval ρ ≠ 0 := Selberg.Explicit.factor_ne_zero G'.toArchimedean (re_line_pos t)
  set E := cexp (((u + (gammaPhase G t - gammaPhase G' t)) : ℝ) * I) with hE
  have hexp : cexp (gammaPhase G t * I) * cexp (u * I) *
      conj (cexp (gammaPhase G' t * I)) = E := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
      ← Complex.exp_add, hE]
    congr 1
    push_cast
    ring
  have hYY : Y * conj Y = ((‖Y‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set R : ℝ := ‖G.eval ρ‖ * ‖Z‖ * ‖G'.eval ρ‖ * ‖Y‖ ^ 2 with hR
  have hR0 : R ≠ 0 := by
    rw [hR]
    exact (mul_pos (mul_pos (mul_pos (norm_pos_iff.mpr hG0) (norm_pos_iff.mpr hZ0))
      (norm_pos_iff.mpr hG0')) (pow_pos (norm_pos_iff.mpr hY0) 2)).ne'
  have hQR : G.eval ρ * X * conj (G'.eval ρ * Y) = R * ((κ * conj κ') * E) := by
    rw [hγ, hγ', hXZ]
    simp only [map_mul, Complex.conj_ofReal]
    calc (‖G.eval ρ‖ : ℂ) * κ * cexp (gammaPhase G t * I) * ((‖Z‖ : ℂ) * cexp (u * I) * Y) *
          ((‖G'.eval ρ‖ : ℂ) * conj κ' * conj (cexp (gammaPhase G' t * I)) * conj Y) =
          ((‖G.eval ρ‖ : ℂ) * ‖Z‖ * ‖G'.eval ρ‖) * (κ * conj κ') *
            (cexp (gammaPhase G t * I) * cexp (u * I) * conj (cexp (gammaPhase G' t * I))) *
            (Y * conj Y) := by ring
      _ = R * ((κ * conj κ') * E) := by
          rw [hexp, hYY, hR]
          push_cast
          ring
  have hc : ‖κ * conj κ'‖ = 1 := by rw [norm_mul, Complex.norm_conj, hκ1, hκ1', one_mul]
  have hE1 : ‖E‖ = 1 := by rw [hE]; exact norm_exp_ofReal_mul_I _
  have hsq := sq_eq_of_eq_mul_conj hR0 hc hE1 hQ hQR
  rw [map_mul, Complex.conj_conj] at hsq
  rw [← hsq, hE, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end B0123

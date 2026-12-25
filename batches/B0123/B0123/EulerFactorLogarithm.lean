module

public import B0072.Basic
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

noncomputable section

namespace B0123

open Complex Filter Topology Metric B0072
open scoped Nat

structure EulerLogCoefficients (a : ArithmeticFunction ℂ) where
  θ : ℝ
  C : ℝ
  coeff : ℕ → ℕ → ℂ
  θ_lt : θ < 1 / 2
  C_pos : 0 < C
  coeff_one : ∀ p : ℕ, p.Prime → coeff p 1 = a p
  norm_coeff_le : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j →
    ‖coeff p j‖ ≤ C * (p : ℝ) ^ ((j : ℝ) * θ)
  hasSum_local : ∀ p : ℕ, p.Prime → ∀ z : ℂ, ‖z‖ < (p : ℝ)⁻¹ →
    HasSum (fun j : ℕ => a (p ^ j) * z ^ j) (cexp (Selberg.localLog (coeff p) z))

theorem SelbergClass.nonempty_eulerLogCoefficients {a : ArithmeticFunction ℂ}
    (h : SelbergClass a) : Nonempty (EulerLogCoefficients a) := by
  classical
  obtain ⟨θ, C, hθ, hC, hp⟩ := h.member.euler
  choose! b hb using hp
  refine ⟨⟨θ, C, b, hθ, hC, fun p hp => (hb p hp).1, fun p hp => (hb p hp).2.1,
    fun p hp z hz => ?_⟩⟩
  obtain ⟨l, h₁, h₂⟩ := (hb p hp).2.2 z hz
  have : Selberg.localLog (b p) z = l := h₁.tsum_eq
  rwa [this]

theorem iteratedDeriv_localLog {p : ℕ} {θ C : ℝ} {b : ℕ → ℂ} (h : Selberg.LogBound p θ C b)
    {k : ℕ} (hk : 0 < k) : iteratedDeriv k (Selberg.localLog b) 0 = k ! * b k := by
  have hp1 : 1 < (p : ℝ) := Nat.one_lt_cast.mpr h.prime.one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  set β : ℕ → ℂ := fun n => if n = 0 then 0 else b n with hβ
  set r : NNReal := ⟨(p : ℝ)⁻¹, by positivity⟩ with hr
  have hrad : (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℂ β).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hβ, hn, h.positive.le]
    · have hb := h.bound n hn
      simp only [hβ, hn.ne', ite_false]
      have h1 : (p : ℝ) ^ ((n : ℝ) * θ) ≤ (p : ℝ) ^ n := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le hp1.le
        have : θ < 1 := by linarith [h.exponent]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      calc ‖b n‖ * ((p : ℝ)⁻¹) ^ n ≤ C * (p : ℝ) ^ ((n : ℝ) * θ) * ((p : ℝ)⁻¹) ^ n := by
            gcongr
        _ ≤ C * (p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ n := by
            gcongr
            exact h.positive.le
        _ = C := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow, mul_one]
  have hps : HasFPowerSeriesOnBall (Selberg.localLog b)
      (FormalMultilinearSeries.ofScalars ℂ β) 0 r := by
    refine ⟨hrad,
      ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (by rw [hr]; exact inv_pos.mpr hp0)),
      fun {y} hy => ?_⟩
    have hy' : ‖y‖ < (p : ℝ)⁻¹ := by
      rw [Metric.mem_eball, edist_zero_right] at hy
      have := ENNReal.coe_lt_coe.mp hy
      exact_mod_cast this
    have h0 := Selberg.localLog_sum h hy'
    rw [zero_add]
    refine (hasSum_nat_add_iff' 1).mp ?_
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, hβ, mul_comm] using h0
  have hf := hps.factorial_smul 1 k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hf
  rw [← hf, FormalMultilinearSeries.ofScalars_apply_eq]
  simp [hβ, hk.ne', nsmul_eq_mul]

theorem eqOn_of_exp_eq {U : Set ℂ} {L F : ℂ → ℂ} (hU : IsOpen U) (hU' : IsPreconnected U)
    (hL : DifferentiableOn ℂ L U) (hF : DifferentiableOn ℂ F U)
    (he : ∀ z ∈ U, cexp (L z) = cexp (F z)) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h0 : L z₀ = F z₀) :
    ∀ z ∈ U, L z = F z := by
  have hd : Set.EqOn (deriv (fun z => L z - F z)) 0 U := by
    intro z hz
    have hLz := (hL.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hFz := (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt
    have hev : (fun w => cexp (L w)) =ᶠ[𝓝 z] fun w => cexp (F w) :=
      Filter.eventually_of_mem (hU.mem_nhds hz) he
    have h1 := hev.deriv_eq
    rw [hLz.cexp.deriv, hFz.cexp.deriv, he z hz] at h1
    have h2 : deriv L z = deriv F z := mul_left_cancel₀ (Complex.exp_ne_zero _) h1
    have h3 : deriv (L - F) z = deriv L z - deriv F z := (hLz.sub hFz).deriv
    rw [show (fun z => L z - F z) = L - F from rfl, h3, h2, sub_self]
    rfl
  intro z hz
  have := hU.is_const_of_deriv_eq_zero hU' (hL.sub hF) hd hz hz₀
  have h' : L z - F z = L z₀ - F z₀ := this
  rw [h0, sub_self] at h'
  exact sub_eq_zero.mp h'

namespace EulerLogCoefficients

variable {a : ArithmeticFunction ℂ} (E : EulerLogCoefficients a)

theorem logBound {p : ℕ} (hp : p.Prime) : Selberg.LogBound p E.θ E.C (E.coeff p) :=
  ⟨hp, E.θ_lt, E.C_pos, E.norm_coeff_le p hp⟩

theorem lSeries_eq (hr : RamanujanBound a) (hm : a.IsMultiplicative) {s : ℂ}
    (hs : 1 < s.re) : Summable (Selberg.logTerm E.coeff s) ∧
      LSeries a s = cexp (∑' i, Selberg.logTerm E.coeff s i) := by
  have hf := Selberg.logTerm_summable (a := a) (b := E.coeff) hr E.θ_lt E.C_pos
    (fun p h => ⟨E.coeff_one p h, E.norm_coeff_le p h⟩) hs
  have hu : Summable (LSeries.term a s) := Selberg.Ramanujan.summable hr hs
  have hh := Selberg.hasProd_of_LSeries hm (s := s) hu.hasSum
  refine ⟨hf, hh.unique ((Selberg.exp_log_product hf).congr_fun ?_)⟩
  intro p
  rw [← Selberg.localSeries_eval]
  have h₂ := E.hasSum_local p.1 p.2 _ (Selberg.prime_power_lt p.2 hs)
  rw [Selberg.localSeries, Selberg.logFactor, h₂.tsum_eq]

theorem norm_coeff_le_pow (hr : RamanujanBound a) (ha : a 1 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ p : ℕ, p.Prime → ∀ k : ℕ, 0 < k →
      ‖E.coeff p k‖ ≤ B ^ k * (p : ℝ) ^ ((k : ℝ) * ε) := by
  obtain ⟨C₀, hC₀⟩ := hr ε hε
  set C₁ := max C₀ 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  refine ⟨4 * C₁, by linarith, fun p hp k hk => ?_⟩
  have hp1 : 1 < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp1
  set q := (p : ℝ) ^ ε with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hp1.le hε.le
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set ρ := 1 / (4 * C₁ * q) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hcoef : ∀ j : ℕ, ‖a (p ^ j)‖ ≤ C₁ * q ^ j := fun j => by
    have h1 := hC₀ (p ^ j)
    have h2 : ((p ^ j : ℕ) : ℝ) ^ ε = q ^ j := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, mul_comm,
        Real.rpow_mul hp0.le, Real.rpow_natCast]
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set U := ball (0 : ℂ) (2 * ρ) with hU
  have hterm : ∀ j : ℕ, ∀ z : ℂ, ‖z‖ ≤ 2 * ρ → ‖a (p ^ j) * z ^ j‖ ≤ C₁ * (1 / 2) ^ j := by
    intro j z hz
    rw [norm_mul, norm_pow]
    have hx : q * ‖z‖ ≤ 1 / 2 := by
      calc q * ‖z‖ ≤ q * (2 * ρ) := by gcongr
        _ = 1 / (2 * C₁) := by first | (rw [hρ]; field_simp; done) | (rw [hρ]; field_simp; ring)
        _ ≤ 1 / 2 := by gcongr; linarith
    calc ‖a (p ^ j)‖ * ‖z‖ ^ j ≤ C₁ * q ^ j * ‖z‖ ^ j := by gcongr; exact hcoef j
      _ = C₁ * (q * ‖z‖) ^ j := by rw [mul_pow, mul_assoc]
      _ ≤ C₁ * (1 / 2) ^ j := by gcongr
  set A : ℂ → ℂ := fun z => ∑' j : ℕ, a (p ^ j) * z ^ j with hA
  have hgeo : Summable fun j : ℕ => C₁ * (1 / 2 : ℝ) ^ j :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hAd : DifferentiableOn ℂ A U :=
    Complex.differentiableOn_tsum_of_summable_norm hgeo (fun j => by fun_prop) isOpen_ball
      fun j z hz => hterm j z (mem_ball_zero_iff.mp hz).le
  have hA1 : ∀ z : ℂ, ‖z‖ < 2 * ρ → ‖A z - 1‖ ≤ 2 * C₁ * (q * ‖z‖) := by
    intro z hz
    set x := q * ‖z‖ with hx
    have hx2 : x ≤ 1 / 2 := by
      calc x ≤ q * (2 * ρ) := by rw [hx]; gcongr
        _ = 1 / (2 * C₁) := by first | (rw [hρ]; field_simp; done) | (rw [hρ]; field_simp; ring)
        _ ≤ 1 / 2 := by gcongr; linarith
    have hx0 : 0 ≤ x := by positivity
    have hs : Summable fun j : ℕ => a (p ^ j) * z ^ j :=
      Summable.of_norm_bounded hgeo fun j => hterm j z hz.le
    have hsplit : A z - 1 = ∑' j : ℕ, a (p ^ (j + 1)) * z ^ (j + 1) := by
      show (∑' j : ℕ, a (p ^ j) * z ^ j) - 1 = _
      rw [hs.tsum_eq_zero_add]
      simp [ha]
    have hgs : HasSum (fun j : ℕ => C₁ * x * x ^ j) (C₁ * x * (1 - x)⁻¹) :=
      (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left _
    rw [hsplit]
    refine (tsum_of_norm_bounded hgs fun j => ?_).trans ?_
    · rw [norm_mul, norm_pow]
      calc ‖a (p ^ (j + 1))‖ * ‖z‖ ^ (j + 1) ≤ C₁ * q ^ (j + 1) * ‖z‖ ^ (j + 1) := by
            gcongr
            exact hcoef _
        _ = C₁ * x * x ^ j := by rw [hx, mul_pow, pow_succ]; ring
    · have h1x : 1 / 2 ≤ 1 - x := by linarith
      have : (1 - x)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]
        linarith
      calc C₁ * x * (1 - x)⁻¹ ≤ C₁ * x * 2 := by gcongr
        _ = 2 * C₁ * x := by ring
  have hslit : ∀ z ∈ U, A z ∈ slitPlane := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    have h1 := hA1 z hz'
    have h2 : 2 * C₁ * (q * ‖z‖) < 1 := by
      calc 2 * C₁ * (q * ‖z‖) < 2 * C₁ * (q * (2 * ρ)) := by gcongr
        _ = 1 := by first | (rw [hρ]; field_simp; done) | (rw [hρ]; field_simp; ring)
    have h3 := (abs_le.mp (Complex.abs_re_le_norm (A z - 1))).1
    rw [Complex.sub_re, Complex.one_re] at h3
    exact Or.inl (by linarith)
  set F : ℂ → ℂ := fun z => Complex.log (A z) with hF
  have hFd : DifferentiableOn ℂ F U := hAd.clog hslit
  set L := Selberg.localLog (E.coeff p) with hL
  have hLd : DifferentiableOn ℂ L (ball 0 ((p : ℝ) ^ (-(1 / 2 : ℝ)))) := (E.logBound hp).on_disk
  set r₀ := min ρ (p : ℝ)⁻¹ with hr₀
  have hr₀0 : 0 < r₀ := lt_min hρ0 (by positivity)
  have hV1 : ball (0 : ℂ) r₀ ⊆ U := ball_subset_ball ((min_le_left _ _).trans (by linarith))
  have hV2 : ball (0 : ℂ) r₀ ⊆ ball 0 ((p : ℝ) ^ (-(1 / 2 : ℝ))) := by
    apply ball_subset_ball ((min_le_right _ _).trans ?_)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp1.le (by norm_num)
  have hA0 : A 0 = 1 := by
    have : (fun j : ℕ => a (p ^ j) * (0 : ℂ) ^ j) = fun j => if j = 0 then 1 else 0 := by
      funext j
      rcases j with _ | j <;> simp [ha]
    rw [hA]
    simp only [this, tsum_ite_eq]
  have heq : ∀ z ∈ ball (0 : ℂ) r₀, L z = F z := by
    refine eqOn_of_exp_eq isOpen_ball (convex_ball 0 r₀).isPreconnected (hLd.mono hV2)
      (hFd.mono hV1) (fun z hz => ?_) (mem_ball_self hr₀0) ?_
    · have hz' : ‖z‖ < (p : ℝ)⁻¹ := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
      have h1 : A z = cexp (L z) := (E.hasSum_local p hp z hz').tsum_eq
      rw [hF]
      simp only
      rw [Complex.exp_log (slitPlane_ne_zero (hslit z (hV1 hz))), h1]
    · simp [hL, hF, hA0]
  have hev : L =ᶠ[𝓝 0] F := Filter.eventually_of_mem (ball_mem_nhds 0 hr₀0) heq
  have hder := hev.iteratedDeriv_eq k
  rw [iteratedDeriv_localLog (E.logBound hp) hk] at hder
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hρ0
    (hFd.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) (C := 1)
    (fun z hz => by
      have hzρ : ‖z‖ = ρ := by simpa using hz
      have h1 := hA1 z (by rw [hzρ]; linarith)
      have h2 : ‖A z - 1‖ ≤ 1 / 2 := by
        refine h1.trans (le_of_eq ?_)
        first | (rw [hzρ, hρ]; field_simp; done) | (rw [hzρ, hρ]; field_simp; ring)
      have h3 := Complex.norm_log_one_add_half_le_self h2
      rw [add_sub_cancel] at h3
      change ‖Complex.log (A z)‖ ≤ 1
      linarith)
  rw [← hder, norm_mul, Complex.norm_natCast, mul_one, ← mul_one_div] at hcauchy
  have hk! : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hle : ‖E.coeff p k‖ ≤ 1 / ρ ^ k := le_of_mul_le_mul_left hcauchy hk!
  calc ‖E.coeff p k‖ ≤ 1 / ρ ^ k := hle
    _ = (4 * C₁) ^ k * q ^ k := by
        rw [hρ, one_div_pow, one_div_one_div, mul_pow]
    _ = (4 * C₁) ^ k * (p : ℝ) ^ ((k : ℝ) * ε) := by
        rw [hq, ← Real.rpow_mul_natCast hp0.le, mul_comm ε]

end EulerLogCoefficients

end B0123

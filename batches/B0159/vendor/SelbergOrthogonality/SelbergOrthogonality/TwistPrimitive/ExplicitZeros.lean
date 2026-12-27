module

public import SelbergOrthogonality.TwistPrimitive.HadamardLog
public import SelbergOrthogonality.TwistPrimitive.Contour
public import SelbergOrthogonality.TwistPrimitive.Completed

@[expose] public section

noncomputable section

open Complex Complex.Hadamard MeasureTheory Filter Set
open scoped Topology

namespace Selberg.Explicit

lemma pow_le_two_pow {u : ℝ} (hu : 0 ≤ u) (N : ℕ) : (1 + u) ^ N ≤ 2 ^ N * (1 + u ^ N) := by
  rcases le_total u 1 with h | h
  · calc (1 + u) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ ≤ 2 ^ N * (1 + u ^ N) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hu N])
  · calc (1 + u) ^ N ≤ (2 * u) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * u ^ N := mul_pow 2 u N
      _ ≤ 2 ^ N * (1 + u ^ N) := by gcongr; linarith

lemma Bump.decay_poly {h : ℝ → ℂ} (hb : Bump h) (N : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, |s.re - 1 / 2| ≤ B → ‖lap h s‖ * (1 + ‖s‖) ^ N ≤ C := by
  obtain ⟨C₀, h₀⟩ := hb.decay 0 B
  obtain ⟨C₁, h₁⟩ := hb.decay N B
  refine ⟨4 ^ N * (|C₀| + |C₁|), by positivity, fun s hs => ?_⟩
  have a := h₀ s hs
  have b := h₁ s hs
  simp only [pow_zero, one_mul] at a
  set u := ‖s - 1 / 2‖
  have hu : 0 ≤ u := norm_nonneg _
  have hs1 : 1 + ‖s‖ ≤ 2 * (1 + u) := by
    have : ‖s‖ ≤ u + ‖(1 / 2 : ℂ)‖ := by
      calc ‖s‖ = ‖(s - 1 / 2) + 1 / 2‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hp : (1 + ‖s‖) ^ N ≤ 4 ^ N * (1 + u ^ N) := by
    calc (1 + ‖s‖) ^ N ≤ (2 * (1 + u)) ^ N := pow_le_pow_left₀ (by positivity) hs1 N
      _ = 2 ^ N * (1 + u) ^ N := mul_pow _ _ _
      _ ≤ 2 ^ N * (2 ^ N * (1 + u ^ N)) := by gcongr; exact pow_le_two_pow hu N
      _ = 4 ^ N * (1 + u ^ N) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  calc ‖lap h s‖ * (1 + ‖s‖) ^ N ≤ ‖lap h s‖ * (4 ^ N * (1 + u ^ N)) := by gcongr
    _ = 4 ^ N * (‖lap h s‖ + u ^ N * ‖lap h s‖) := by ring
    _ ≤ 4 ^ N * (|C₀| + |C₁|) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self C₀, le_abs_self C₁]) (by positivity)

lemma poly_bound (P : Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, ‖P.eval s‖ ≤ C * (1 + ‖s‖) ^ P.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, by positivity, fun s => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul, norm_pow]
  gcongr
  calc ‖s‖ ^ i ≤ (1 + ‖s‖) ^ i := by gcongr; linarith
    _ ≤ (1 + ‖s‖) ^ P.natDegree := pow_le_pow_right₀ (by linarith [norm_nonneg s]) hi'

lemma one_le_dist_of_re {σ : ℝ} {ρ : ℂ} (h : 1 ≤ |σ - ρ.re|) (t : ℝ) :
    1 ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
  refine h.trans ?_
  calc |σ - ρ.re| = |((σ : ℂ) + t * I - ρ).re| := by simp
    _ ≤ _ := Complex.abs_re_le_norm _

variable {a : Coeff} {A : Archimedean} {m : ℕ} {g : ℂ → ℂ} {h : ℝ → ℂ}

theorem zero_side (hC : Continuation a A m g) (hE : GlobalEuler a) (hb : Bump h) :
    (∀ p : divisorZeroIndex₀ (xi A m g) univ, xi A m g (divisorZeroIndex₀_val p) = 0) ∧
    Summable (fun p : divisorZeroIndex₀ (xi A m g) univ => lap h (divisorZeroIndex₀_val p)) ∧
    VerticalIntegral (fun s => lap h s * logDeriv (xi A m g) s) 2 -
        VerticalIntegral (fun s => lap h s * logDeriv (xi A m g) s) (-1) =
      2 * Real.pi * I * ((analyticOrderNatAt (xi A m g) 0 : ℂ) * lap h 0 +
        ∑' p : divisorZeroIndex₀ (xi A m g) univ, lap h (divisorZeroIndex₀_val p)) := by
  set Ξ := xi A m g with hΞ
  have hdiff : Differentiable ℂ Ξ := xi_differentiable hC
  obtain ⟨D, C, hC0, hbd⟩ := xi_bound hC
  have hord : EntireOfOrderAtMost (D : ℝ) Ξ :=
    EntireOfOrderAtMost.of_norm_le_exp hdiff ⟨C, hC0, fun z => by
      rw [Real.rpow_natCast]; exact hbd z⟩
  have hnot : ∃ z, Ξ z ≠ 0 := ⟨2, xi_ne_zero_of_one_lt hC hE (by norm_num)⟩
  obtain ⟨P, hsum, hzero, hlog⟩ := logDeriv_hadamard hdiff hnot hord
  set k := analyticOrderNatAt Ξ 0 with hk
  set Φ := lap h with hΦ
  set ρ : divisorZeroIndex₀ Ξ univ → ℂ := fun p => divisorZeroIndex₀_val p with hρ
  set y : divisorZeroIndex₀ Ξ univ → ℝ := fun p => ‖ρ p‖⁻¹ ^ (D + 1) with hy
  have hρ0 : ∀ p, ρ p ≠ 0 := fun p => divisorZeroIndex₀_val_ne_zero p
  have hre : ∀ p, 0 ≤ (ρ p).re ∧ (ρ p).re ≤ 1 := fun p => xi_zero_re hC hE (hzero p)
  set T : divisorZeroIndex₀ Ξ univ → ℂ → ℂ := fun p s => (s / ρ p) ^ D / (s - ρ p) with hT
  have hΦd : Differentiable ℂ Φ := hb.differentiable
  have hstrip : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → |s.re - 1 / 2| ≤ 3 / 2 := by
    intro s h1 h2; rw [abs_le]; constructor <;> linarith
  obtain ⟨K₂, hK₂0, hK₂⟩ := hb.decay_poly 2 (3 / 2)
  obtain ⟨Kd, hKd0, hKd⟩ := hb.decay_poly (D + 3) (3 / 2)
  obtain ⟨CP, hCP0, hCP⟩ := poly_bound P.derivative
  obtain ⟨KP, hKP0, hKP⟩ := hb.decay_poly (P.derivative.natDegree + 2) (3 / 2)
  have hσ : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ t : ℝ,
      Ξ (σ + t * I) ≠ 0 ∧ ∀ p, 1 ≤ ‖(σ : ℂ) + t * I - ρ p‖ := by
    intro σ hσ t
    rcases hσ with rfl | rfl
    · refine ⟨xi_ne_zero_of_one_lt hC hE (by norm_num), fun p => ?_⟩
      refine one_le_dist_of_re ?_ t
      rw [abs_of_nonneg (by linarith [(hre p).2])]; linarith [(hre p).2]
    · refine ⟨xi_ne_zero_of_neg hC hE (by simp), fun p => ?_⟩
      refine one_le_dist_of_re ?_ t
      rw [abs_of_neg (by linarith [(hre p).1])]; linarith [(hre p).1]
  have hTb : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ t : ℝ, ∀ p,
      ‖Φ (σ + t * I) * T p (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ 2 ≤ 2 * Kd * y p := by
    intro σ hσ' t p
    have h1 := norm_hadamardTerm_le D (hρ0 p) ((hσ σ hσ' t).2 p)
    have h2 := hKd (σ + t * I) (by rcases hσ' with rfl | rfl <;> simp <;> norm_num)
    have hyp : 0 ≤ y p := by positivity
    rw [norm_mul]
    calc ‖Φ (σ + t * I)‖ * ‖T p (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ 2
        ≤ ‖Φ (σ + t * I)‖ * (2 * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1) * y p) *
            (1 + ‖(σ : ℂ) + t * I‖) ^ 2 := by gcongr
      _ = 2 * y p * (‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 3)) := by ring
      _ ≤ 2 * y p * Kd := by gcongr
      _ = 2 * Kd * y p := by ring
  have hTc : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ p,
      Continuous fun t : ℝ => Φ (σ + t * I) * T p (σ + t * I) := by
    intro σ hσ' p
    refine (hΦd.continuous.comp (by fun_prop)).mul ?_
    refine Continuous.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have := (hσ σ hσ' t).2 p
    rw [ht, norm_zero] at this
    linarith
  have hTi : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ p,
      Integrable fun t : ℝ => Φ (σ + t * I) * T p (σ + t * I) := fun σ hσ' p =>
    line_integrable (F := fun s => Φ s * T p s) (hTc σ hσ' p) (hTb σ hσ' · p)
  obtain ⟨Kl, hKl⟩ : ∃ Kl : ℝ, ∀ σ : ℝ, σ = 2 ∨ σ = -1 →
      Integrable (fun t : ℝ => ‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1)) ∧
      ∫ t : ℝ, ‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1) ≤ Kl := by
    have hI : ∀ σ : ℝ, σ = 2 ∨ σ = -1 →
        Integrable (fun t : ℝ => ‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1)) := by
      intro σ hσ'
      refine (integrable_inv_one_add_sq.const_mul Kd).mono' ?_ (Eventually.of_forall fun t => ?_)
      · have h1 : Continuous fun t : ℝ => Φ ((σ : ℂ) + t * I) :=
          hΦd.continuous.comp (by fun_prop)
        have h2 : Continuous fun t : ℝ => ‖(σ : ℂ) + t * I‖ := by fun_prop
        exact (h1.norm.mul ((continuous_const.add h2).pow _)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have h2 := hKd (σ + t * I) (by rcases hσ' with rfl | rfl <;> norm_num)
        have := le_inv_of_decay (s := (σ : ℂ) + t * I) (C := Kd) (by positivity)
          (show ‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1) *
              (1 + ‖(σ : ℂ) + t * I‖) ^ 2 ≤ Kd by
            calc _ = ‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 3) := by ring
              _ ≤ Kd := h2)
        have e : ((σ : ℂ) + t * I).im = t := by simp
        rw [e] at this
        exact this
    refine ⟨max (∫ t : ℝ, ‖Φ (2 + t * I)‖ * (1 + ‖(2 : ℂ) + t * I‖) ^ (D + 1))
      (∫ t : ℝ, ‖Φ (-1 + t * I)‖ * (1 + ‖(-1 : ℂ) + t * I‖) ^ (D + 1)), fun σ hσ' => ⟨hI σ hσ', ?_⟩⟩
    rcases hσ' with rfl | rfl
    · push_cast; exact le_max_left _ _
    · push_cast; exact le_max_right _ _
  have hTn : ∀ σ : ℝ, σ = 2 ∨ σ = -1 →
      Summable fun p => ∫ t : ℝ, ‖Φ (σ + t * I) * T p (σ + t * I)‖ := by
    intro σ hσ'
    refine (hsum.mul_left (2 * Kl)).of_nonneg_of_le (fun p => integral_nonneg fun t => norm_nonneg _)
      fun p => ?_
    have hyp : 0 ≤ y p := by positivity
    calc ∫ t : ℝ, ‖Φ (σ + t * I) * T p (σ + t * I)‖
        ≤ ∫ t : ℝ, 2 * y p * (‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1)) := by
          refine integral_mono (hTi σ hσ' p).norm ((hKl σ hσ').1.const_mul _) fun t => ?_
          rw [norm_mul]
          have h1 := norm_hadamardTerm_le D (hρ0 p) ((hσ σ hσ' t).2 p)
          calc ‖Φ (σ + t * I)‖ * ‖T p (σ + t * I)‖
              ≤ ‖Φ (σ + t * I)‖ * (2 * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1) * y p) := by
                gcongr
            _ = _ := by ring
      _ = 2 * y p * ∫ t : ℝ, ‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ (D + 1) :=
          integral_const_mul _ _
      _ ≤ 2 * y p * Kl := by gcongr; exact (hKl σ hσ').2
      _ = 2 * Kl * y p := by ring
  set F : ℂ → ℂ := fun s => Φ s * logDeriv Ξ s with hF
  set Ap : ℂ → ℂ := fun s => Φ s * P.derivative.eval s with hAp
  set Ak : ℂ → ℂ := fun s => Φ s * ((k : ℂ) / s) with hAk
  have hsplit : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ t : ℝ, F (σ + t * I) =
      Ap (σ + t * I) + Ak (σ + t * I) + ∑' p, Φ (σ + t * I) * T p (σ + t * I) := by
    intro σ hσ' t
    simp only [hF, hAp, hAk, hT]
    rw [hlog _ (hσ σ hσ' t).1, tsum_mul_left]
    ring
  have hnorm1 : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ t : ℝ, 1 ≤ ‖(σ : ℂ) + t * I‖ := by
    intro σ hσ' t
    calc (1 : ℝ) ≤ |σ| := by rcases hσ' with rfl | rfl <;> norm_num
      _ = |((σ : ℂ) + t * I).re| := by simp
      _ ≤ _ := Complex.abs_re_le_norm _
  have hlineσ : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → |((σ : ℂ) + (0 : ℝ) * I).re - 1 / 2| ≤ 3 / 2 := by
    intro σ hσ'; rcases hσ' with rfl | rfl <;> norm_num
  have hstripσ : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ t : ℝ, |((σ : ℂ) + t * I).re - 1 / 2| ≤ 3 / 2 := by
    intro σ hσ' t; rcases hσ' with rfl | rfl <;> norm_num
  have hApb : ∀ s : ℂ, |s.re - 1 / 2| ≤ 3 / 2 → ‖Ap s‖ * (1 + ‖s‖) ^ 2 ≤ CP * KP := by
    intro s hs
    simp only [hAp, norm_mul]
    have h1 := hCP s
    have h2 := hKP s hs
    calc ‖Φ s‖ * ‖P.derivative.eval s‖ * (1 + ‖s‖) ^ 2
        ≤ ‖Φ s‖ * (CP * (1 + ‖s‖) ^ P.derivative.natDegree) * (1 + ‖s‖) ^ 2 := by gcongr
      _ = CP * (‖Φ s‖ * (1 + ‖s‖) ^ (P.derivative.natDegree + 2)) := by ring
      _ ≤ CP * KP := by gcongr
  have hAkb : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ t : ℝ,
      ‖Ak (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ 2 ≤ k * K₂ := by
    intro σ hσ' t
    have h1 := hnorm1 σ hσ' t
    have h2 := hK₂ (σ + t * I) (hstripσ σ hσ' t)
    simp only [hAk, norm_mul, norm_div, Complex.norm_natCast]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc ‖Φ (σ + t * I)‖ * (k / ‖(σ : ℂ) + t * I‖) * (1 + ‖(σ : ℂ) + t * I‖) ^ 2
        ≤ ‖Φ (σ + t * I)‖ * (k / 1) * (1 + ‖(σ : ℂ) + t * I‖) ^ 2 := by gcongr
      _ = k * (‖Φ (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ 2) := by ring
      _ ≤ k * K₂ := by gcongr
  have hAkc : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → Continuous fun t : ℝ => Ak (σ + t * I) := by
    intro σ hσ'
    refine (hΦd.continuous.comp (by fun_prop)).mul (Continuous.div continuous_const
      (by fun_prop) fun t ht => ?_)
    have := hnorm1 σ hσ' t
    rw [ht, norm_zero] at this
    linarith
  have hApc : ∀ σ : ℝ, Continuous fun t : ℝ => Ap (σ + t * I) := fun σ =>
    (hΦd.continuous.comp (by fun_prop)).mul ((Polynomial.differentiable _).continuous.comp (by fun_prop))
  have hlogc : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → Continuous fun t : ℝ => F (σ + t * I) := by
    intro σ hσ'
    have hd : Continuous (deriv Ξ) := (hdiff.contDiff (n := 1)).continuous_deriv le_rfl
    refine (hΦd.continuous.comp (by fun_prop)).mul ?_
    simp only [logDeriv_apply]
    exact Continuous.div (hd.comp (by fun_prop)) (hdiff.continuous.comp (by fun_prop))
      fun t => (hσ σ hσ' t).1
  have hSb : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → ∀ t : ℝ,
      ‖∑' p, Φ (σ + t * I) * T p (σ + t * I)‖ * (1 + ‖(σ : ℂ) + t * I‖) ^ 2 ≤
        2 * (∑' p, y p) * Kd := by
    intro σ hσ' t
    set u := 1 + ‖(σ : ℂ) + t * I‖
    have hu : 0 ≤ u := by positivity
    have hsum' : HasSum (fun p => ‖Φ (σ + t * I)‖ * (2 * u ^ (D + 1) * y p))
        (‖Φ (σ + t * I)‖ * (2 * u ^ (D + 1) * ∑' p, y p)) :=
      (hsum.hasSum.mul_left (2 * u ^ (D + 1))).mul_left _
    have hle := tsum_of_norm_bounded (f := fun p => Φ (σ + t * I) * T p (σ + t * I)) hsum'
      fun p => by
      rw [norm_mul]
      gcongr
      exact norm_hadamardTerm_le D (hρ0 p) ((hσ σ hσ' t).2 p)
    have h2 := hKd (σ + t * I) (hstripσ σ hσ' t)
    have hy0 : 0 ≤ ∑' p, y p := tsum_nonneg fun p => by positivity
    calc ‖∑' p, Φ (σ + t * I) * T p (σ + t * I)‖ * u ^ 2
        ≤ ‖Φ (σ + t * I)‖ * (2 * u ^ (D + 1) * ∑' p, y p) * u ^ 2 :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 2 * (∑' p, y p) * (‖Φ (σ + t * I)‖ * u ^ (D + 3)) := by ring
      _ ≤ 2 * (∑' p, y p) * Kd := by gcongr
  have hV : ∀ σ : ℝ, σ = 2 ∨ σ = -1 → VerticalIntegral F σ =
      VerticalIntegral Ap σ + VerticalIntegral Ak σ +
        ∑' p, VerticalIntegral (fun s => Φ s * T p s) σ := by
    intro σ hσ'
    have hApi : Integrable fun t : ℝ => Ap (σ + t * I) :=
      line_integrable (hApc σ) fun t => hApb _ (hstripσ σ hσ' t)
    have hAki : Integrable fun t : ℝ => Ak (σ + t * I) :=
      line_integrable (hAkc σ hσ') (hAkb σ hσ')
    have hSc : Continuous fun t : ℝ => ∑' p, Φ (σ + t * I) * T p (σ + t * I) := by
      have : (fun t : ℝ => ∑' p, Φ (σ + t * I) * T p (σ + t * I)) =
          fun t : ℝ => F (σ + t * I) - Ap (σ + t * I) - Ak (σ + t * I) := by
        funext t; rw [hsplit σ hσ' t]; ring
      rw [this]
      exact ((hlogc σ hσ').sub (hApc σ)).sub (hAkc σ hσ')
    have hSi : Integrable fun t : ℝ => ∑' p, Φ (σ + t * I) * T p (σ + t * I) :=
      line_integrable (F := fun s => ∑' p, Φ s * T p s) hSc (hSb σ hσ')
    have hint := integral_tsum_of_summable_integral_norm (hTi σ hσ') (hTn σ hσ')
    have hAA : Integrable fun t : ℝ => Ap (σ + t * I) + Ak (σ + t * I) := hApi.add hAki
    simp only [VerticalIntegral, smul_eq_mul]
    rw [integral_congr_ae (Eventually.of_forall (hsplit σ hσ')), integral_add hAA hSi,
      integral_add hApi hAki, ← hint, tsum_mul_left]
    ring
  have hP0 : VerticalIntegral Ap 2 = VerticalIntegral Ap (-1) := by
    refine shift_strip (by norm_num) (hΦd.mul (Polynomial.differentiable _)).differentiableOn
      fun s h1 h2 => hApb s (hstrip s h1 h2)
  have hk0 : VerticalIntegral Ak 2 - VerticalIntegral Ak (-1) =
      2 * Real.pi * I * ((k : ℂ) * Φ 0) := by
    have e : Ak = fun s => ((k : ℂ) * Φ s) / (s - 0) := by
      funext s; simp only [hAk, sub_zero]; ring
    rw [e]
    refine residue_strip (hΦd.const_mul _) (by norm_num) (C := k * K₂) (fun s h1 h2 => ?_)
      (by norm_num) (by norm_num)
    rw [norm_mul, Complex.norm_natCast, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK₂ s (hstrip s h1 h2)) (Nat.cast_nonneg k)
  have hres : ∀ p, VerticalIntegral (fun s => Φ s * T p s) 2 -
      VerticalIntegral (fun s => Φ s * T p s) (-1) = 2 * Real.pi * I * Φ (ρ p) := by
    intro p
    have e : (fun s => Φ s * T p s) = fun s => (Φ s * (s / ρ p) ^ D) / (s - ρ p) := by
      funext s; simp only [hT]; ring
    rw [e]
    have hρρ : Φ (ρ p) * (ρ p / ρ p) ^ D = Φ (ρ p) := by
      rw [div_self (hρ0 p), one_pow, mul_one]
    rw [← hρρ]
    refine residue_strip (G := fun s => Φ s * (s / ρ p) ^ D)
      (fun s => (hΦd s).mul ((differentiableAt_id.div_const _).pow _)) (by norm_num)
      (C := ‖ρ p‖⁻¹ ^ D * Kd) (fun s h1 h2 => ?_) (by linarith [(hre p).1])
      (by linarith [(hre p).2])
    have h2 := hKd s (hstrip s h1 h2)
    rw [norm_mul, norm_pow, norm_div]
    have hs1 : ‖s‖ ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
    have hb1 : 1 ≤ 1 + ‖s‖ := by linarith [norm_nonneg s]
    calc ‖Φ s‖ * (‖s‖ / ‖ρ p‖) ^ D * (1 + ‖s‖) ^ 2
        = ‖ρ p‖⁻¹ ^ D * (‖Φ s‖ * (‖s‖ ^ D * (1 + ‖s‖) ^ 2)) := by
          rw [div_pow, div_eq_mul_inv, inv_pow]; ring
      _ ≤ ‖ρ p‖⁻¹ ^ D * (‖Φ s‖ * (1 + ‖s‖) ^ (D + 3)) := by
          gcongr
          calc ‖s‖ ^ D * (1 + ‖s‖) ^ 2 ≤ (1 + ‖s‖) ^ D * (1 + ‖s‖) ^ 2 := by gcongr
            _ = (1 + ‖s‖) ^ (D + 2) := by ring
            _ ≤ (1 + ‖s‖) ^ (D + 3) := pow_le_pow_right₀ hb1 (by omega)
      _ ≤ ‖ρ p‖⁻¹ ^ D * Kd := by gcongr
  have hVs : ∀ σ : ℝ, σ = 2 ∨ σ = -1 →
      Summable fun p => VerticalIntegral (fun s => Φ s * T p s) σ := by
    intro σ hσ'
    refine ((hTn σ hσ').of_norm_bounded (g := fun p => ∫ t : ℝ, ‖Φ (σ + t * I) * T p (σ + t * I)‖)
      fun p => norm_integral_le_integral_norm _).mul_left I |>.congr fun p => ?_
    simp [VerticalIntegral, smul_eq_mul]
  have hdiffsum := ((hVs 2 (.inl rfl)).sub (hVs (-1) (.inr (by norm_num))))
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hsumΦ : Summable fun p => Φ (ρ p) := by
    rw [← summable_mul_left_iff hpi]
    exact hdiffsum.congr hres
  refine ⟨hzero, hsumΦ, ?_⟩
  rw [hV 2 (.inl rfl), hV (-1) (.inr (by norm_num)), hP0]
  have htsum : (∑' p, VerticalIntegral (fun s => Φ s * T p s) 2) -
      ∑' p, VerticalIntegral (fun s => Φ s * T p s) (-1) =
      2 * Real.pi * I * ∑' p, Φ (ρ p) := by
    rw [← (hVs 2 (.inl rfl)).tsum_sub (hVs (-1) (.inr (by norm_num))), ← tsum_mul_left]
    exact tsum_congr hres
  linear_combination hk0 + htsum

end Selberg.Explicit

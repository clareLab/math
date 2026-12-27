module

public import B0142.Sharp.ClippedProjection
public import B0142.Sharp.Grid
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

theorem sum_two_pow_mul_exp_le {L : ℝ} (hL : 2 ≤ L) (M : ℕ) :
    ∑ m ∈ Finset.range M, 2 ^ m * (2 * exp (-((L + m) ^ 2 / 2))) ≤ 8 * exp (-L) := by
  have he : exp (-1) < 3 / 8 := by
    have h1 : exp (-1) * exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_gt_d9
    have h3 := Real.exp_pos (-1)
    nlinarith
  have hterm : ∀ m : ℕ, 2 ^ m * (2 * exp (-((L + m) ^ 2 / 2))) ≤
      2 * exp (-L) * (2 * exp (-1)) ^ m := by
    intro m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : exp (-((L + m) ^ 2 / 2)) ≤ exp (-L) * exp (-1) ^ m := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L + m) (by linarith : (0 : ℝ) ≤ L + m - 2)])
    calc 2 ^ m * (2 * exp (-((L + m) ^ 2 / 2))) ≤
          2 ^ m * (2 * (exp (-L) * exp (-1) ^ m)) := by gcongr
      _ = 2 * exp (-L) * (2 * exp (-1)) ^ m := by rw [mul_pow]; ring
  have hr1 : 2 * exp (-1) < 1 := by linarith
  have hg : ∑ m ∈ Finset.range M, (2 * exp (-1)) ^ m ≤ 4 := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := M) (by positivity) hr1
    rw [← Finset.range_eq_Ico, pow_zero] at h
    have h4 : 1 / (1 - 2 * exp (-1)) ≤ 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  calc ∑ m ∈ Finset.range M, 2 ^ m * (2 * exp (-((L + m) ^ 2 / 2))) ≤
        ∑ m ∈ Finset.range M, 2 * exp (-L) * (2 * exp (-1)) ^ m :=
        Finset.sum_le_sum fun m _ ↦ hterm m
    _ = 2 * exp (-L) * ∑ m ∈ Finset.range M, (2 * exp (-1)) ^ m := by rw [Finset.mul_sum]
    _ ≤ 2 * exp (-L) * 4 := by gcongr
    _ = 8 * exp (-L) := by ring

theorem exists_slice_count {J : ℝ} (hJ0 : 0 < J) (hJ1 : J ≤ 1) :
    ∃ M : ℕ, (M : ℝ) ^ 2 * J ≤ 4 * √(√J) * √J ∧ exp (-(M : ℝ)) ≤ 24 * √J := by
  set q := √(√(√J)) with hq
  have hq0 : 0 < q := by positivity
  have hq2 : q ^ 2 = √(√J) := Real.sq_sqrt (by positivity)
  have hq4 : q ^ 4 = √J := by
    rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq2, Real.sq_sqrt (by positivity)]
  have hq8 : q ^ 8 = J := by
    rw [show q ^ 8 = (q ^ 4) ^ 2 by ring, hq4, Real.sq_sqrt hJ0.le]
  set M : ℕ := ⌈q⁻¹⌉₊ with hM
  have hM1 : q⁻¹ ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < q⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.2 hq0.le)
  have hqq : q⁻¹ * q = 1 := inv_mul_cancel₀ hq0.ne'
  have hq1 : q ≤ 1 := by
    by_contra h
    have : 1 < q ^ 8 := one_lt_pow₀ (not_le.1 h) (by norm_num)
    linarith
  have hMq1 : 1 ≤ (M : ℝ) * q := by
    nlinarith [mul_le_mul_of_nonneg_right hM1 hq0.le]
  have hMq2 : (M : ℝ) * q ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hM2.le hq0.le]
  refine ⟨M, ?_, ?_⟩
  · calc (M : ℝ) ^ 2 * J = ((M : ℝ) * q) ^ 2 * q ^ 6 := by rw [← hq8]; ring
      _ ≤ 2 ^ 2 * q ^ 6 := by gcongr
      _ = 4 * √(√J) * √J := by rw [← hq2, ← hq4]; ring
  · have h1 : (M : ℝ) ^ 4 / 24 ≤ exp M := by
      have h := Real.pow_div_factorial_le_exp (M : ℝ) (Nat.cast_nonneg M) 4
      rwa [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at h
    have h2 : 1 ≤ 24 * q ^ 4 * exp M := by
      calc (1 : ℝ) ≤ ((M : ℝ) * q) ^ 4 := one_le_pow₀ hMq1
        _ = 24 * q ^ 4 * ((M : ℝ) ^ 4 / 24) := by ring
        _ ≤ 24 * q ^ 4 * exp M := by gcongr
    have h3 : exp (-(M : ℝ)) * exp M = 1 := by rw [← Real.exp_add]; simp
    calc exp (-(M : ℝ)) = exp (-(M : ℝ)) * 1 := (mul_one _).symm
      _ ≤ exp (-(M : ℝ)) * (24 * q ^ 4 * exp M) := by gcongr
      _ = 24 * q ^ 4 * (exp (-(M : ℝ)) * exp M) := by ring
      _ = 24 * √J := by rw [h3, hq4, mul_one]

set_option maxHeartbeats 2000000 in
theorem varianceCondExp_le_euclidean {η : ℝ} (hη : 0 < η) {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s) (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d N : ℕ) (Ω α : Type) [MeasurableSpace Ω] [MeasurableSpace α]
      (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → α) (G : Ω → EuclideanSpace ℝ (Fin d))
      (χ : α → EuclideanSpace ℝ (Fin d)) (f : α → EuclideanSpace ℝ (Fin N)),
      Measurable T → Measurable G → Measurable χ → Measurable f →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G T P →
      (∀ τ, ‖f τ‖ ≤ 1) →
      Integrable (fun y ↦ ψ (marginalDensity P (fun ω ↦ χ (T ω)) y))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
        δ →
      varianceCondExp P (fun ω ↦ f (T ω)) (fun ω ↦ χ (T ω) + G ω) ≤
        2 * √(∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) * covarianceHSNorm P (fun ω ↦ f (T ω)) +
        η * √(∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set θ : ℝ := min 1 (η / 40) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθη : θ ≤ η / 40 := min_le_right _ _
  set K : ℕ := ⌈512000 / η ^ 2⌉₊ + 1 with hKdef
  have hK : 0 < K := Nat.succ_pos _
  have hKr : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hKη : 1280 / (K : ℝ) ≤ (η / 20) ^ 2 := by
    have h1 : 512000 / η ^ 2 ≤ (K : ℝ) := by
      have := Nat.le_ceil (512000 / η ^ 2)
      rw [hKdef]
      push_cast
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hKr]
    nlinarith
  set θ' : ℝ := 1 + 1 / θ with hθ'
  have hθ'0 : 0 < θ' := by positivity
  set c : ℝ := min (η ^ 2 / (11200 * K)) (η / (θ' * K * 2 ^ 52)) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hc1 : c * (11200 * K) ≤ η ^ 2 := by
    have := min_le_left (η ^ 2 / (11200 * K)) (η / (θ' * K * 2 ^ 52))
    rw [← hc, le_div_iff₀ (by positivity)] at this
    exact this
  have hc2 : θ' * K * c ≤ η / 2 ^ 52 := by
    have := min_le_right (η ^ 2 / (11200 * K)) (η / (θ' * K * 2 ^ 52))
    rw [← hc, le_div_iff₀ (by positivity)] at this
    rw [le_div_iff₀ (by positivity)]
    linarith
  set L : ℝ := max 2 (-log c) with hL
  have hL2 : 2 ≤ L := le_max_left _ _
  have hL0 : 0 ≤ L := by linarith
  have hexpL : exp (-L) ≤ c := by
    calc exp (-L) ≤ exp (-(-log c)) := exp_le_exp.2 (neg_le_neg (le_max_right _ _))
      _ = c := by rw [neg_neg, exp_log hc0]
  set c₂ : ℝ := η / (θ' * K * 2 ^ 51) with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  have hc₂e : θ' * K * c₂ = η / 2 ^ 51 := by
    rw [hc₂]
    field_simp
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := varianceCondExp_le_bounded (K := K) (ρ := √K * L) (η := η / 10)
    (by positivity) (by positivity) hψm hψ1 hψ2 hψ3
  refine ⟨min (min δ₁ (1 / 64)) (c₂ ^ 4), lt_min (lt_min hδ₁ (by norm_num)) (by positivity), ?_⟩
  intro d N Ω α _ _ P _ T G χ f hT hG hχ hf hGlaw hind hf1 hψi hJδ
  set J := ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
    ∂stdGaussian (EuclideanSpace ℝ (Fin d)) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun y ↦
    nonneg_of_divergence_bounds hψ1 hψ2 (marginalDensity_pos (hχ.comp hT) y)
  have hJ64 : J ≤ 1 / 64 := hJδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hJδ₁ : J ≤ δ₁ := hJδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hJc : J ≤ c₂ ^ 4 := hJδ.trans (min_le_right _ _)
  set s := √J with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg J
  set card : ℝ := (Fintype.card (Fin K × Fin N → Bool) : ℝ) with hcard
  have hcard0 : 0 < card := card_fun_bool_pos
  have hcs0 : 0 ≤ card * s := mul_nonneg hcard0.le hs0
  set cf := covarianceHSNorm P (fun ω ↦ f (T ω)) with hcf
  have hcf0 : 0 ≤ cf := Real.sqrt_nonneg _
  have hcf4 : cf ≤ 4 := (covarianceHSNorm_le (fun ω ↦ hf1 (T ω))).trans (by norm_num)
  have hcoord : ∀ τ j, |f τ j| ≤ 1 := fun τ j ↦ abs_apply_le_of_norm_le (hf1 τ) j
  set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ χ (T ω) + G ω with hY
  set Rp : (Fin K × Fin N → Bool) → ℝ := fun ε ↦
    varianceCondExp P (fun ω ↦ projectionVector ε (f (T ω))) Y with hRp
  set Rw : (Fin K × Fin N → Bool) → ℝ := fun ε ↦
    varianceCondExp P (fun ω ↦ clippedProjection L ε (f (T ω))) Y with hRw
  set Qe : (Fin K × Fin N → Bool) → Fin K → ℝ := fun ε a ↦ varianceCondExp P
    (fun ω ↦ randomProjection ε (ofLp (f (T ω))) a -
      max (-L) (min (randomProjection ε (ofLp (f (T ω))) a) L)) Y with hQe
  set Cp : (Fin K × Fin N → Bool) → ℝ := fun ε ↦
    covarianceHSNorm P (fun ω ↦ projectionVector ε (f (T ω))) with hCp
  set Ae : (Fin K × Fin N → Bool) → ℝ := fun ε ↦
    ∑ a, ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - L) 0 ^ 2 ∂P with hAe
  set Be : (Fin K × Fin N → Bool) → ℝ := fun ε ↦
    ∫ ω, ‖projectionVector ε (f (T ω))‖ ^ 2 ∂P with hBe
  have hAe0 : ∀ ε, 0 ≤ Ae ε := fun ε ↦
    Finset.sum_nonneg fun a _ ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hBe0 : ∀ ε, 0 ≤ Be ε := fun ε ↦ integral_nonneg fun ω ↦ sq_nonneg _
  have hR : card * varianceCondExp P (fun ω ↦ f (T ω)) Y = ∑ ε, Rp ε := by
    have h : ∑ ε : Fin K × Fin N → Bool, ∑ a, varianceCondExp P
        (fun ω ↦ randomProjection ε (ofLp (f (T ω))) a) Y =
        card * varianceCondExp P (fun ω ↦ f (T ω)) Y :=
      sum_varianceCondExp_randomProjection hK hT hG hχ hGlaw hind hf hf1
    rw [← h]
    refine Finset.sum_congr rfl fun ε _ ↦ ?_
    exact (varianceCondExp_eq_sum_coord hT hG hχ hGlaw hind
      (f := fun τ ↦ projectionVector ε (f τ)) ((measurable_projectionVector ε).comp hf)
      (fun τ ↦ norm_projectionVector_le hK ε (hf1 τ))).symm
  have hB1 : ∀ ε, Rp ε ≤ (1 + θ) * Rw ε + θ' * ∑ a, Qe ε a := fun ε ↦
    varianceCondExp_projectionVector_le hK hT hG hχ hGlaw hind hf hf1 hL0 ε hθ0
  have hB2 : ∀ ε, Rw ε ≤
      2 * s * covarianceHSNorm P (fun ω ↦ clippedProjection L ε (f (T ω))) + η / 10 * s :=
    fun ε ↦ hδ₁' d Ω α P T G χ (fun τ ↦ clippedProjection L ε (f τ)) hT hG hχ
      ((measurable_clippedProjection L ε).comp hf) hGlaw hind
      (fun τ ↦ norm_clippedProjection_le hL0 ε (f τ)) hψi hJδ₁
  have hB3 : ∀ ε, covarianceHSNorm P (fun ω ↦ clippedProjection L ε (f (T ω))) ≤
      Cp ε + 2 * √(Ae ε * Be ε) := fun ε ↦
    covarianceHSNorm_clippedProjection_le hK hT hf hf1 hL0 ε
  have hC1 : ∑ ε, Cp ε ≤ card * (cf + η / 20) := by
    have hsq : ∑ ε, Cp ε ^ 2 ≤ card * (cf ^ 2 + 1280 / K) :=
      sum_sq_covarianceHSNorm_projectionVector_le hK hT hf hf1
    have hcs : (∑ ε, Cp ε) ^ 2 ≤ card * ∑ ε, Cp ε ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Cp)
      rwa [Finset.card_univ, ← hcard] at h
    have h0 : 0 ≤ ∑ ε, Cp ε := Finset.sum_nonneg fun ε _ ↦ Real.sqrt_nonneg _
    have h2 : (∑ ε, Cp ε) ^ 2 ≤ (card * (cf + η / 20)) ^ 2 := by
      calc (∑ ε, Cp ε) ^ 2 ≤ card * ∑ ε, Cp ε ^ 2 := hcs
        _ ≤ card * (card * (cf ^ 2 + 1280 / K)) := mul_le_mul_of_nonneg_left hsq hcard0.le
        _ ≤ card * (card * (cf + η / 20) ^ 2) := by
          gcongr
          nlinarith [mul_nonneg hη.le hcf0]
        _ = (card * (cf + η / 20)) ^ 2 := by ring
    have h3 := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_sq h0, Real.sqrt_sq (by positivity)] at h3
  have hsumA : ∑ ε, Ae ε ≤ K * (card * (7 * exp (-L))) := by
    have h : ∀ a : Fin K, ∑ ε : Fin K × Fin N → Bool,
        ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - L) 0 ^ 2 ∂P ≤
          card * (7 * exp (-L)) := fun a ↦
      sum_integral_sq_sub_randomProjection_le hK hT hf hf1 a L
    calc ∑ ε, Ae ε = ∑ a : Fin K, ∑ ε : Fin K × Fin N → Bool,
          ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - L) 0 ^ 2 ∂P := by
          simp only [hAe]
          exact Finset.sum_comm
      _ ≤ ∑ _a : Fin K, card * (7 * exp (-L)) := Finset.sum_le_sum fun a _ ↦ h a
      _ = K * (card * (7 * exp (-L))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsumB : ∑ ε, Be ε ≤ card := by
    have h : ∑ ε : Fin K × Fin N → Bool, ∫ ω, ‖projectionVector ε (f (T ω))‖ ^ 2 ∂P =
        card * ∫ ω, ‖f (T ω)‖ ^ 2 ∂P := sum_integral_norm_sq_projectionVector hK hT hf hf1
    have h1 : ∫ ω, ‖f (T ω)‖ ^ 2 ∂P ≤ 1 := by
      calc ∫ ω, ‖f (T ω)‖ ^ 2 ∂P ≤ ∫ _ω, (1 : ℝ) ∂P :=
            integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
              (ae_of_all _ fun ω ↦ by
                have := hf1 (T ω)
                nlinarith [norm_nonneg (f (T ω))])
        _ = 1 := by simp
    calc ∑ ε, Be ε = card * ∫ ω, ‖f (T ω)‖ ^ 2 ∂P := h
      _ ≤ card * 1 := mul_le_mul_of_nonneg_left h1 hcard0.le
      _ = card := mul_one _
  have hC2 : ∑ ε, 2 * √(Ae ε * Be ε) ≤ card * (η / 20) := by
    have h7 : 7 * K * exp (-L) ≤ η ^ 2 / 1600 := by
      have h1 : 7 * K * exp (-L) ≤ 7 * K * c := mul_le_mul_of_nonneg_left hexpL (by positivity)
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have hAB : (∑ ε, Ae ε) * ∑ ε, Be ε ≤ (card * (η / 40)) ^ 2 := by
      calc (∑ ε, Ae ε) * ∑ ε, Be ε ≤ (K * (card * (7 * exp (-L)))) * card :=
            mul_le_mul hsumA hsumB (Finset.sum_nonneg fun ε _ ↦ hBe0 ε) (by positivity)
        _ = card ^ 2 * (7 * K * exp (-L)) := by ring
        _ ≤ card ^ 2 * (η ^ 2 / 1600) := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = (card * (η / 40)) ^ 2 := by ring
    calc ∑ ε, 2 * √(Ae ε * Be ε) = 2 * ∑ ε, √(Ae ε) * √(Be ε) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ε _ ↦ by rw [Real.sqrt_mul (hAe0 ε)]
      _ ≤ 2 * (√(∑ ε, Ae ε) * √(∑ ε, Be ε)) := by
          have h := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := Ae) (g := Be) hAe0 hBe0
          linarith
      _ = 2 * √((∑ ε, Ae ε) * ∑ ε, Be ε) := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun ε _ ↦ hAe0 ε)]
      _ ≤ 2 * √((card * (η / 40)) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hAB) (by norm_num)
      _ = card * (η / 20) := by rw [Real.sqrt_sq (by positivity)]; ring
  have hQ : ∀ (ε : Fin K × Fin N → Bool) (a : Fin K) (M : ℕ), Qe ε a ≤
      3 * 2 ^ 44 * s * ∑ m ∈ Finset.range M, 2 ^ m *
        ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P +
      3 * 2 ^ 43 * (M : ℝ) ^ 2 * J +
      12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P :=
    fun ε a M ↦ varianceCondExp_clip_le hT hG hχ hGlaw hind hψm hψ1 hψ2 hψi hJ64
      (x := fun τ ↦ randomProjection ε (ofLp (f τ)) a)
      ((measurable_randomProjection ε a).comp hf)
      (fun τ ↦ abs_randomProjection_le hK ε (hcoord τ) a) hL0 M
  have hpm : ∀ (a : Fin K) (M : ℕ), ∑ m ∈ Finset.range M, 2 ^ m *
      ∑ ε : Fin K × Fin N → Bool,
        ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P ≤
      card * (8 * exp (-L)) := by
    intro a M
    calc _ ≤ ∑ m ∈ Finset.range M, card * (2 ^ m * (2 * exp (-((L + m) ^ 2 / 2)))) :=
          Finset.sum_le_sum fun m _ ↦ by
            have h : ∑ ε : Fin K × Fin N → Bool,
                ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0)
                  ∂P ≤ card * (2 * exp (-((L + m) ^ 2 / 2))) :=
              sum_integral_indicator_randomProjection_le hK hT hf hf1 a
                (add_nonneg hL0 (Nat.cast_nonneg m))
            calc 2 ^ m * ∑ ε : Fin K × Fin N → Bool,
                  ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0)
                    ∂P ≤ 2 ^ m * (card * (2 * exp (-((L + m) ^ 2 / 2)))) :=
                  mul_le_mul_of_nonneg_left h (by positivity)
              _ = card * (2 ^ m * (2 * exp (-((L + m) ^ 2 / 2)))) := by ring
      _ = card * ∑ m ∈ Finset.range M, 2 ^ m * (2 * exp (-((L + m) ^ 2 / 2))) := by
          rw [Finset.mul_sum]
      _ ≤ card * (8 * exp (-L)) := by
          gcongr
          exact sum_two_pow_mul_exp_le hL2 M
  have hQa : ∀ (a : Fin K) (M : ℕ), ∑ ε, Qe ε a ≤
      card * (3 * 2 ^ 47 * s * exp (-L)) + card * (3 * 2 ^ 43 * (M : ℝ) ^ 2 * J) +
        ∑ ε : Fin K × Fin N → Bool,
          12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P := by
    intro a M
    have h1 : ∑ ε, Qe ε a ≤ ∑ ε : Fin K × Fin N → Bool, (3 * 2 ^ 44 * s *
        ∑ m ∈ Finset.range M, 2 ^ m *
          ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P +
        3 * 2 ^ 43 * (M : ℝ) ^ 2 * J +
        12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P) :=
      Finset.sum_le_sum fun ε _ ↦ hQ ε a M
    have h2 : ∑ ε : Fin K × Fin N → Bool, (3 * 2 ^ 44 * s *
        ∑ m ∈ Finset.range M, 2 ^ m *
          ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P +
        3 * 2 ^ 43 * (M : ℝ) ^ 2 * J +
        12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P) =
        ∑ ε : Fin K × Fin N → Bool, 3 * 2 ^ 44 * s * ∑ m ∈ Finset.range M, 2 ^ m *
          ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P +
        card * (3 * 2 ^ 43 * (M : ℝ) ^ 2 * J) +
        ∑ ε : Fin K × Fin N → Bool,
          12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← hcard]
    have e1 : ∑ ε : Fin K × Fin N → Bool, 3 * 2 ^ 44 * s * ∑ m ∈ Finset.range M, 2 ^ m *
        ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P =
        3 * 2 ^ 44 * s * ∑ m ∈ Finset.range M, 2 ^ m * ∑ ε : Fin K × Fin N → Bool,
          ∫ ω, (if L + m < |randomProjection ε (ofLp (f (T ω))) a| then (1 : ℝ) else 0) ∂P := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
    have h3 := mul_le_mul_of_nonneg_left (hpm a M) (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 44 * s)
    linarith
  have hQall : ∀ M : ℕ, ∑ ε, ∑ a, Qe ε a ≤ K * (card * (3 * 2 ^ 47 * s * exp (-L))) +
      K * (card * (3 * 2 ^ 43 * (M : ℝ) ^ 2 * J)) +
      ∑ a : Fin K, ∑ ε : Fin K × Fin N → Bool,
        12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P := by
    intro M
    calc ∑ ε, ∑ a, Qe ε a = ∑ a, ∑ ε, Qe ε a := Finset.sum_comm
      _ ≤ ∑ a : Fin K, (card * (3 * 2 ^ 47 * s * exp (-L)) +
          card * (3 * 2 ^ 43 * (M : ℝ) ^ 2 * J) + ∑ ε : Fin K × Fin N → Bool,
          12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P) :=
        Finset.sum_le_sum fun a _ ↦ hQa a M
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
  have hMc : ∃ M : ℕ, θ' * (K * (card * (3 * 2 ^ 43 * (M : ℝ) ^ 2 * J)) +
      ∑ a : Fin K, ∑ ε : Fin K × Fin N → Bool,
        12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P) ≤
      card * (η / 10) * s := by
    rcases hJ0.eq_or_lt with h0 | h0
    · refine ⟨N, ?_⟩
      have ht : ∀ (a : Fin K) (ε : Fin K × Fin N → Bool),
          ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + N)) 0 ^ 2 ∂P = 0 := by
        intro a ε
        have hz : ∀ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + N)) 0 ^ 2 = 0 :=
          fun ω ↦ by
            have := abs_randomProjection_le hK ε (hcoord (T ω)) a
            rw [max_eq_right (by linarith)]
            norm_num
        simp only [hz, integral_zero]
      have hs00 : s = 0 := by rw [hs, ← h0, Real.sqrt_zero]
      simp only [ht, mul_zero, Finset.sum_const_zero, add_zero, hs00, ← h0, le_refl]
    · obtain ⟨M, hM1, hM2⟩ := exists_slice_count h0 (by linarith)
      refine ⟨M, ?_⟩
      have hq : √(√J) ≤ c₂ := by
        have h1 : √J ≤ c₂ ^ 2 := by
          rw [show c₂ ^ 4 = (c₂ ^ 2) ^ 2 by ring] at hJc
          calc √J ≤ √((c₂ ^ 2) ^ 2) := Real.sqrt_le_sqrt hJc
            _ = c₂ ^ 2 := Real.sqrt_sq (by positivity)
        calc √(√J) ≤ √(c₂ ^ 2) := Real.sqrt_le_sqrt h1
          _ = c₂ := Real.sqrt_sq hc₂0.le
      have a1 : (M : ℝ) ^ 2 * J ≤ 4 * c₂ * s := by
        calc (M : ℝ) ^ 2 * J ≤ 4 * √(√J) * √J := hM1
          _ ≤ 4 * c₂ * √J := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hq (by norm_num)) (Real.sqrt_nonneg _)
      have hexp : exp (-(L + M)) ≤ c * (24 * s) := by
        rw [neg_add, Real.exp_add]
        exact mul_le_mul hexpL hM2 (by positivity) hc0.le
      have a2 : ∑ a : Fin K, ∑ ε : Fin K × Fin N → Bool,
          12 * ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P ≤
          12 * (K * (card * (7 * (c * (24 * s))))) := by
        calc _ = 12 * ∑ a : Fin K, ∑ ε : Fin K × Fin N → Bool,
              ∫ ω, max (|randomProjection ε (ofLp (f (T ω))) a| - (L + M)) 0 ^ 2 ∂P := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]
          _ ≤ 12 * ∑ _a : Fin K, card * (7 * exp (-(L + M))) := by
              gcongr with a
              exact sum_integral_sq_sub_randomProjection_le hK hT hf hf1 a (L + M)
          _ ≤ 12 * ∑ _a : Fin K, card * (7 * (c * (24 * s))) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hexp (by norm_num)) hcard0.le) (by norm_num)
          _ = 12 * (K * (card * (7 * (c * (24 * s))))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have b1 : θ' * (K * (card * (3 * 2 ^ 43 * (M : ℝ) ^ 2 * J))) ≤
          θ' * K * c₂ * (card * s) * (3 * 2 ^ 45) := by
        have := mul_le_mul_of_nonneg_left a1
          (by positivity : (0 : ℝ) ≤ θ' * K * card * (3 * 2 ^ 43))
        linarith
      have b2 : θ' * (12 * (K * (card * (7 * (c * (24 * s)))))) ≤
          η / 2 ^ 52 * (card * s) * 2016 := by
        have e : θ' * (12 * (K * (card * (7 * (c * (24 * s)))))) =
            θ' * K * c * (card * s) * 2016 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hcs0) (by norm_num)
      have b3 : θ' * K * c₂ * (card * s) * (3 * 2 ^ 45) = η * (card * s) * (3 / 64) := by
        rw [hc₂e]
        ring
      have b4 := mul_le_mul_of_nonneg_left a2 hθ'0.le
      have hηcs : 0 ≤ η * (card * s) := mul_nonneg hη.le hcs0
      nlinarith [b1, b2, b3, b4, hηcs]
  have hLpart : θ' * (K * (card * (3 * 2 ^ 47 * s * exp (-L)))) ≤ card * (η / 10) * s := by
    have d1 : θ' * K * exp (-L) ≤ η / 2 ^ 52 :=
      (mul_le_mul_of_nonneg_left hexpL (by positivity)).trans hc2
    have e : θ' * (K * (card * (3 * 2 ^ 47 * s * exp (-L)))) =
        θ' * K * exp (-L) * (card * s) * (3 * 2 ^ 47) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right d1 hcs0)
      (by norm_num : (0 : ℝ) ≤ 3 * 2 ^ 47)
    nlinarith [mul_nonneg hη.le hcs0]
  have hC3 : θ' * ∑ ε, ∑ a, Qe ε a ≤ card * (η / 5) * s := by
    obtain ⟨M, hM⟩ := hMc
    have h := mul_le_mul_of_nonneg_left (hQall M) hθ'0.le
    nlinarith [hLpart, hM]
  have hsum1 : ∑ ε, Rp ε ≤ (1 + θ) * ∑ ε, Rw ε + θ' * ∑ ε, ∑ a, Qe ε a := by
    calc ∑ ε, Rp ε ≤ ∑ ε, ((1 + θ) * Rw ε + θ' * ∑ a, Qe ε a) :=
          Finset.sum_le_sum fun ε _ ↦ hB1 ε
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hsum2 : ∑ ε, Rw ε ≤ 2 * s * (card * (cf + η / 20) + card * (η / 20)) +
      card * (η / 10 * s) := by
    calc ∑ ε, Rw ε ≤ ∑ ε, (2 * s * (Cp ε + 2 * √(Ae ε * Be ε)) + η / 10 * s) :=
          Finset.sum_le_sum fun ε _ ↦ by
            have := mul_le_mul_of_nonneg_left (hB3 ε) (by positivity : (0 : ℝ) ≤ 2 * s)
            linarith [hB2 ε]
      _ = 2 * s * (∑ ε, Cp ε + ∑ ε, 2 * √(Ae ε * Be ε)) + card * (η / 10 * s) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hcard,
            ← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 2 * s * (card * (cf + η / 20) + card * (η / 20)) + card * (η / 10 * s) :=
          by
            have := mul_le_mul_of_nonneg_left (add_le_add hC1 hC2) (by positivity : (0 : ℝ) ≤ 2 * s)
            linarith
  have hmain : card * varianceCondExp P (fun ω ↦ f (T ω)) Y ≤
      card * ((1 + θ) * (2 * s * (cf + η / 10) + η / 10 * s) + η / 5 * s) := by
    rw [hR]
    have h1 := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ 1 + θ)
    nlinarith [hsum1, hC3]
  have hfin : (1 + θ) * (2 * s * (cf + η / 10) + η / 10 * s) + η / 5 * s ≤
      2 * s * cf + η * s := by
    have k1 : θ * cf ≤ η / 10 := by nlinarith
    have k2 : θ * s * cf ≤ η / 10 * s := by nlinarith [mul_le_mul_of_nonneg_right k1 hs0]
    have k3 : θ * (η * s) ≤ η * s := mul_le_of_le_one_left (by positivity) hθ1
    nlinarith [k2, k3]
  exact le_of_mul_le_mul_left (hmain.trans (mul_le_mul_of_nonneg_left hfin hcard0.le)) hcard0

end B0142

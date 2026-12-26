module

public import B0130.ParabolicExpansion

@[expose] public section

namespace B0130

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped symmDiff
open B0070

theorem tendsto_div_pow_of_abs_sub_le {f : ℝ → ℝ} {a D : ℝ} {k : ℕ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 → |f t - a * t ^ k| ≤ D * t ^ (k + 2)) :
    Tendsto (fun t ↦ f t / t ^ k) (𝓝[>] 0) (𝓝 a) := by
  have hD : Tendsto (fun t : ℝ ↦ D * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ ↦ D * t ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_ hD
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
  have ht0 : 0 < t := ht.1
  have htk : 0 < t ^ k := pow_pos ht0 k
  have e : f t / t ^ k - a = (f t - a * t ^ k) / t ^ k := by
    rw [sub_div, mul_div_assoc, div_self htk.ne', mul_one]
  rw [Real.norm_eq_abs, e, abs_div, abs_of_pos htk, div_le_iff₀ htk]
  calc |f t - a * t ^ k| ≤ D * t ^ (k + 2) := h t ht0 ht.2.le
    _ = D * t ^ 2 * t ^ k := by ring

theorem sq_le_and_pow_four_le {t c : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (hc : |c| ≤ 20 * t ^ 3) : c ^ 2 ≤ 400 * t ^ 4 ∧ c ^ 4 ≤ 160000 * t ^ 4 := by
  have h2 : c ^ 2 ≤ 400 * t ^ 6 := by
    have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rw [sq_abs] at h
    linarith [show (20 * t ^ 3) ^ 2 = 400 * t ^ 6 by ring]
  have h64 : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one ht0.le (by linarith) (by norm_num)
  have h124 : t ^ 12 ≤ t ^ 4 := pow_le_pow_of_le_one ht0.le (by linarith) (by norm_num)
  have h4 := pow_le_pow_left₀ (sq_nonneg c) h2 2
  have e1 : (c ^ 2) ^ 2 = c ^ 4 := by ring
  have e2 : (400 * t ^ 6) ^ 2 = 160000 * t ^ 12 := by ring
  rw [e1, e2] at h4
  exact ⟨by linarith, by linarith⟩

theorem exists_abs_integral_ornsteinUhlenbeck_halfSpace_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ D : ℝ, ∀ t c : ℝ, 0 < t → t ≤ 1 / 4 →
      (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} = 1 / 2 →
      |∫ z, ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1 z -
          {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0}.indicator 1 z) *
          ornsteinUhlenbeck ρ
            ((halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0).indicator 1) z ∂γ[2] -
          phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) * t ^ 2| ≤ D * t ^ 4 := by
  refine ⟨phi 0 ^ 2 * ((ρ / √(1 - ρ ^ 2)) ^ 3 / 6 + ρ / √(1 - ρ ^ 2) / 2) * 1280480 +
    phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) * 200, fun t c ht0 ht1 h ↦ ?_⟩
  rw [integral_mul_ornsteinUhlenbeck_halfSpace_parabolic hρ0 hρ1]
  have hE := abs_integral_mul_ornsteinUhlenbeck_halfSpace_sub_le hρ0
    ((stdGaussian_real_parabolic_eq_half_iff t c).1 h)
  obtain ⟨hc2, hc4⟩ := sq_le_and_pow_four_le ht0 ht1 (parabolic_half_properties ht0 ht1 h).1
  have hM := integral_parabolic_pow_four_le t c
  set M := ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1
  set κ := ρ / √(1 - ρ ^ 2)
  have hκ : 0 ≤ κ := div_nonneg hρ0 (Real.sqrt_nonneg _)
  have hC : 0 ≤ phi 0 ^ 2 * (κ ^ 3 / 6 + κ / 2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (div_nonneg (pow_nonneg hκ 3) (by norm_num))
      (div_nonneg hκ (by norm_num)))
  have hB : 0 ≤ phi 0 ^ 2 * κ := mul_nonneg (sq_nonneg _) hκ
  have k1 := mul_le_mul_of_nonneg_left (show M ≤ 1280480 * t ^ 4 by linarith) hC
  have k2 := mul_le_mul_of_nonneg_left hc2 hB
  have k3 := mul_nonneg hB (sq_nonneg c)
  have k4 := mul_nonneg hB (pow_nonneg ht0.le 4)
  rw [abs_le] at hE ⊢
  constructor <;> linarith

theorem exists_abs_deficit_parabolic_sub_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ D : ℝ, ∀ t c : ℝ, 0 < t → t ≤ 1 / 4 →
      (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} = 1 / 2 →
      |noiseStability ρ (halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) -
          noiseStability ρ {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} -
          2 * (1 - ρ) * (phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2))) * t ^ 2| ≤ D * t ^ 4 := by
  obtain ⟨E, hE⟩ := exists_abs_integral_ornsteinUhlenbeck_halfSpace_sub_le hρ0 hρ1
  refine ⟨2 * E + phi 0 ^ 2 / √(1 - ρ ^ 2) * 1280480 / (1 - ρ) +
    phi 0 ^ 2 / √(1 - ρ ^ 2) * 400, fun t c ht0 ht1 h ↦ ?_⟩
  have hη := hE t c ht0 ht1 h
  rw [noiseStability_sub_noiseStability (measurableSet_parabolic t c)
    (measurableSet_halfSpace _ _) ⟨by linarith, hρ1.le⟩,
    integral_mul_ornsteinUhlenbeck_parabolic hρ0 hρ1]
  have hQ := abs_integral_mul_ornsteinUhlenbeck_parabolic_sub_le hρ0 hρ1 t c
  obtain ⟨hc2, hc4⟩ := sq_le_and_pow_four_le ht0 ht1 (parabolic_half_properties ht0 ht1 h).1
  have hM := integral_parabolic_pow_four_le t c
  set M := ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1
  have e : phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) = ρ * (phi 0 ^ 2 / √(1 - ρ ^ 2)) := by ring
  rw [e] at hη ⊢
  set K := phi 0 ^ 2 / √(1 - ρ ^ 2)
  have hK : 0 ≤ K := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have h1ρ : 0 < 1 - ρ := by linarith
  have k1 : K * M / (1 - ρ) ≤ K * 1280480 / (1 - ρ) * t ^ 4 := by
    calc K * M / (1 - ρ) ≤ K * (1280480 * t ^ 4) / (1 - ρ) :=
          (div_le_div_iff_of_pos_right h1ρ).2
            (mul_le_mul_of_nonneg_left (show M ≤ 1280480 * t ^ 4 by linarith) hK)
      _ = K * 1280480 / (1 - ρ) * t ^ 4 := by ring
  have k2 := mul_le_mul_of_nonneg_left hc2 hK
  have k3 := mul_nonneg hK (sq_nonneg c)
  have k4 := mul_nonneg hK (pow_nonneg ht0.le 4)
  rw [abs_le] at hη hQ ⊢
  constructor <;> linarith

theorem exists_abs_symmDiff_parabolic_sub_le :
    ∃ D : ℝ, ∀ t c : ℝ, 0 < t → t ≤ 1 / 4 →
      (γ[2]).real {z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} = 1 / 2 →
      |(γ[2]).real ({z : EuclideanSpace ℝ (Fin 2) | t * (z 1 ^ 2 - 1) + c ≤ z 0} ∆
          halfSpace (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) -
          4 * phi 0 * phi 1 * t| ≤ D * t ^ 3 := by
  refine ⟨phi 0 * (20 + 1280882 / 12), fun t c ht0 ht1 h ↦ ?_⟩
  rw [stdGaussian_real_symmDiff_parabolic]
  have hS := abs_symmDiff_parabolic_sub_le ht0 c
  have hc := (parabolic_half_properties ht0 ht1 h).1
  obtain ⟨hc2, hc4⟩ := sq_le_and_pow_four_le ht0 ht1 hc
  have hM := integral_parabolic_pow_four_le t c
  set M := ∫ y, (t * (y ^ 2 - 1) + c) ^ 4 ∂gaussianReal 0 1
  have hφ := phi_pos 0
  have ht5 : t ^ 5 ≤ t ^ 3 := pow_le_pow_of_le_one ht0.le (by linarith) (by norm_num)
  have k1 : M / t ≤ 1280480 * t ^ 3 := by
    rw [div_le_iff₀ ht0]
    linarith
  have k2 : t * (2 * t ^ 2 + c ^ 2) ≤ 402 * t ^ 3 := by
    have := mul_le_mul_of_nonneg_left hc2 ht0.le
    linarith
  have k3 := mul_le_mul_of_nonneg_left hc hφ.le
  have k4 := mul_le_mul_of_nonneg_left (add_le_add k2 k1)
    (div_nonneg hφ.le (by norm_num : (0 : ℝ) ≤ 12))
  have k5 := mul_nonneg hφ.le (abs_nonneg c)
  rw [abs_le] at hS ⊢
  constructor <;> linarith

theorem deficit_symmDiff_limit_eq {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    2 * (1 - ρ) * (phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2))) / (4 * phi 0 * phi 1) ^ 2 =
      exp 1 * π * ρ * √(1 - ρ) / (4 * √(1 + ρ)) := by
  have h0 : phi 0 ^ 2 = 1 / (2 * π) := by
    rw [show phi 0 = (√(2 * π))⁻¹ by simp [phi], inv_pow, Real.sq_sqrt (by positivity), one_div]
  have h1 : phi 1 ^ 2 = 1 / (2 * π) * (exp 1)⁻¹ := by
    have he : exp ((0 ^ 2 - 1 ^ 2) / 2 : ℝ) ^ 2 = (exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      norm_num
    rw [phi_eq_mul_exp 0 1, mul_pow, h0, he]
  have hs : √(1 - ρ ^ 2) = √(1 - ρ) * √(1 + ρ) := by
    rw [← Real.sqrt_mul (by linarith)]
    congr 1
    ring
  have ha := Real.sq_sqrt (show 0 ≤ 1 - ρ by linarith)
  have ha0 : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  have hb0 : 0 < √(1 + ρ) := Real.sqrt_pos.2 (by linarith)
  have hπ := Real.pi_pos
  have he := Real.exp_pos 1
  rw [hs, mul_pow, mul_pow, h0, h1]
  generalize √(1 - ρ) = a at ha ha0 ⊢
  generalize √(1 + ρ) = b at hb0 ⊢
  rw [← ha]
  field_simp
  ring

theorem deficit_parabolic_asymptotics :
    let γ := stdGaussian (EuclideanSpace ℝ (Fin 2))
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let H := halfSpace e₁ 0
    let A : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun t c ↦ {x | t * (x 1 ^ 2 - 1) + c ≤ x 0}
    let Δ : ℝ → Set (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ρ B ↦
      noiseStability ρ H - noiseStability ρ B
    let η : ℝ → Set (EuclideanSpace ℝ (Fin 2)) → ℝ := fun ρ B ↦
      ∫ x, (H.indicator 1 x - B.indicator 1 x) * ornsteinUhlenbeck ρ (H.indicator 1) x ∂γ
    (∀ t : ℝ, 0 < t → t ≤ 1 / 4 → ∃! c : ℝ, γ.real (A t c) = 1 / 2) ∧
    (∀ c : ℝ → ℝ, (∀ t : ℝ, 0 < t → t ≤ 1 / 4 → γ.real (A t (c t)) = 1 / 2) →
      (∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
        |c t| ≤ 20 * t ^ 3 ∧ ∃ τ : ℝ, 0 < τ ∧ ∫ x in A t (c t), x ∂γ = τ • e₁) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        Tendsto (fun t ↦ Δ ρ (A t (c t)) / η ρ (A t (c t))) (𝓝[>] 0) (𝓝 (2 * (1 - ρ))) ∧
        Tendsto (fun t ↦ Δ ρ (A t (c t)) / γ.real (A t (c t) ∆ H) ^ 2) (𝓝[>] 0)
          (𝓝 (exp 1 * π * ρ * √(1 - ρ) / (4 * √(1 + ρ))))) ∧
    ∀ ρ δ : ℝ, 0 < ρ → ρ < 1 → 0 < δ →
      ∃ B : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet B ∧ γ.real B = 1 / 2 ∧
        (∃ τ : ℝ, 0 ≤ τ ∧ ∫ x in B, x ∂γ = τ • e₁) ∧
        Δ ρ B ≤ (2 * (1 - ρ) + δ) * η ρ B ∧
        Δ ρ B ≤ (exp 1 * π / 4 + δ) * ρ * √(1 - ρ) * γ.real (B ∆ H) ^ 2 := by
  intro γ e₁ H A Δ η
  have key : ∀ c : ℝ → ℝ, (∀ t : ℝ, 0 < t → t ≤ 1 / 4 → γ.real (A t (c t)) = 1 / 2) →
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        Tendsto (fun t ↦ η ρ (A t (c t)) / t ^ 2) (𝓝[>] 0)
          (𝓝 (phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)))) ∧
        Tendsto (fun t ↦ γ.real (A t (c t) ∆ H) / t) (𝓝[>] 0) (𝓝 (4 * phi 0 * phi 1)) ∧
        Tendsto (fun t ↦ Δ ρ (A t (c t)) / η ρ (A t (c t))) (𝓝[>] 0) (𝓝 (2 * (1 - ρ))) ∧
        Tendsto (fun t ↦ Δ ρ (A t (c t)) / γ.real (A t (c t) ∆ H) ^ 2) (𝓝[>] 0)
          (𝓝 (exp 1 * π * ρ * √(1 - ρ) / (4 * √(1 + ρ)))) := by
    intro c hc ρ hρ0 hρ1
    obtain ⟨D₁, h₁⟩ := exists_abs_deficit_parabolic_sub_le hρ0.le hρ1
    obtain ⟨D₂, h₂⟩ := exists_abs_integral_ornsteinUhlenbeck_halfSpace_sub_le hρ0.le hρ1
    obtain ⟨D₃, h₃⟩ := exists_abs_symmDiff_parabolic_sub_le
    have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
    have hK : 0 < phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) :=
      mul_pos (pow_pos (phi_pos 0) 2) (div_pos hρ0 hs)
    have hσ0 : 0 < 4 * phi 0 * phi 1 :=
      mul_pos (mul_pos (by norm_num) (phi_pos 0)) (phi_pos 1)
    have hΔ : Tendsto (fun t ↦ Δ ρ (A t (c t)) / t ^ 2) (𝓝[>] 0)
        (𝓝 (2 * (1 - ρ) * (phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2))))) :=
      tendsto_div_pow_of_abs_sub_le fun t ht0 ht1 ↦ h₁ t (c t) ht0 ht1 (hc t ht0 ht1)
    have hη : Tendsto (fun t ↦ η ρ (A t (c t)) / t ^ 2) (𝓝[>] 0)
        (𝓝 (phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)))) :=
      tendsto_div_pow_of_abs_sub_le fun t ht0 ht1 ↦ h₂ t (c t) ht0 ht1 (hc t ht0 ht1)
    have hσ : Tendsto (fun t ↦ γ.real (A t (c t) ∆ H) / t) (𝓝[>] 0)
        (𝓝 (4 * phi 0 * phi 1)) := by
      have h := tendsto_div_pow_of_abs_sub_le (k := 1) (D := D₃)
        (f := fun t ↦ γ.real (A t (c t) ∆ H)) (a := 4 * phi 0 * phi 1) fun t ht0 ht1 ↦ by
          rw [pow_one]
          exact h₃ t (c t) ht0 ht1 (hc t ht0 ht1)
      simpa only [pow_one] using h
    have hR1 : Tendsto (fun t ↦ Δ ρ (A t (c t)) / η ρ (A t (c t))) (𝓝[>] 0)
        (𝓝 (2 * (1 - ρ))) := by
      have h := hΔ.div hη hK.ne'
      have e : 2 * (1 - ρ) * (phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2))) /
          (phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2))) = 2 * (1 - ρ) := by
        rw [mul_div_assoc, div_self hK.ne', mul_one]
      rw [e] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      show Δ ρ (A t (c t)) / t ^ 2 / (η ρ (A t (c t)) / t ^ 2) =
        Δ ρ (A t (c t)) / η ρ (A t (c t))
      exact div_div_div_cancel_right₀ (pow_ne_zero 2 ht'.ne') _ _
    have hR2 : Tendsto (fun t ↦ Δ ρ (A t (c t)) / γ.real (A t (c t) ∆ H) ^ 2) (𝓝[>] 0)
        (𝓝 (exp 1 * π * ρ * √(1 - ρ) / (4 * √(1 + ρ)))) := by
      have h := hΔ.div (hσ.pow 2) (pow_ne_zero 2 hσ0.ne')
      rw [deficit_symmDiff_limit_eq hρ0 hρ1] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (0 : ℝ) < t := ht
      show Δ ρ (A t (c t)) / t ^ 2 / (γ.real (A t (c t) ∆ H) / t) ^ 2 =
        Δ ρ (A t (c t)) / γ.real (A t (c t) ∆ H) ^ 2
      rw [div_pow]
      exact div_div_div_cancel_right₀ (pow_ne_zero 2 ht'.ne') _ _
    exact ⟨hη, hσ, hR1, hR2⟩
  refine ⟨fun t ht0 ht1 ↦ existsUnique_parabolic_half ht0 ht1, fun c hc ↦
    ⟨fun t ht0 ht1 ↦ parabolic_half_properties ht0 ht1 (hc t ht0 ht1), fun ρ hρ0 hρ1 ↦
      ⟨(key c hc ρ hρ0 hρ1).2.2.1, (key c hc ρ hρ0 hρ1).2.2.2⟩⟩, ?_⟩
  intro ρ δ hρ0 hρ1 hδ
  have hex : ∀ t : ℝ, ∃ c : ℝ, 0 < t → t ≤ 1 / 4 → γ.real (A t c) = 1 / 2 := fun t ↦
    if h : 0 < t ∧ t ≤ 1 / 4 then
      ⟨(existsUnique_parabolic_half h.1 h.2).exists.choose,
        fun _ _ ↦ (existsUnique_parabolic_half h.1 h.2).exists.choose_spec⟩
    else ⟨0, fun h0 h1 ↦ (h ⟨h0, h1⟩).elim⟩
  choose c hc using hex
  obtain ⟨hη, hσ, hR1, hR2⟩ := key c hc ρ hρ0 hρ1
  have hs : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hK : 0 < phi 0 ^ 2 * (ρ / √(1 - ρ ^ 2)) :=
    mul_pos (pow_pos (phi_pos 0) 2) (div_pos hρ0 hs)
  have hσ0 : 0 < 4 * phi 0 * phi 1 :=
    mul_pos (mul_pos (by norm_num) (phi_pos 0)) (phi_pos 1)
  have hr : 0 < √(1 - ρ) := Real.sqrt_pos.2 (by linarith)
  have hδ' : 0 < δ * ρ * √(1 - ρ) := mul_pos (mul_pos hδ hρ0) hr
  obtain ⟨t, ht1, ht2, ht3, ht4, ht0, ht5⟩ :=
    ((hR1.eventually (gt_mem_nhds (show 2 * (1 - ρ) < 2 * (1 - ρ) + δ by linarith))).and
      ((hR2.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ'))).and
      ((hη.eventually (lt_mem_nhds hK)).and ((hσ.eventually (lt_mem_nhds hσ0)).and
      (eventually_mem_set.2 (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))))))).exists
  have ht1' : Δ ρ (A t (c t)) / η ρ (A t (c t)) < 2 * (1 - ρ) + δ := ht1
  have ht2' : Δ ρ (A t (c t)) / γ.real (A t (c t) ∆ H) ^ 2 <
      exp 1 * π * ρ * √(1 - ρ) / (4 * √(1 + ρ)) + δ * ρ * √(1 - ρ) := ht2
  have ht3' : 0 < η ρ (A t (c t)) / t ^ 2 := ht3
  have ht4' : 0 < γ.real (A t (c t) ∆ H) / t := ht4
  have hct := hc t ht0 ht5.le
  obtain ⟨-, τ, hτ, hbar⟩ := parabolic_half_properties ht0 ht5.le hct
  have hηpos : 0 < η ρ (A t (c t)) := by
    have h := mul_pos ht3' (pow_pos ht0 2)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 ht0.ne')] at h
  have hσpos : 0 < γ.real (A t (c t) ∆ H) := by
    have h := mul_pos ht4' ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at h
  refine ⟨A t (c t), measurableSet_parabolic t (c t), hct, ⟨τ, hτ.le, hbar⟩, ?_, ?_⟩
  · exact ((div_lt_iff₀ hηpos).1 ht1').le
  · have hσ2 := pow_pos hσpos 2
    have hlt := (div_lt_iff₀ hσ2).1 ht2'
    have h1 : 1 ≤ √(1 + ρ) := by
      have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ρ by linarith)
      rwa [Real.sqrt_one] at h
    have hL : exp 1 * π * ρ * √(1 - ρ) / (4 * √(1 + ρ)) ≤ exp 1 * π / 4 * ρ * √(1 - ρ) := by
      have hp : 0 ≤ exp 1 * π * ρ * √(1 - ρ) :=
        mul_nonneg (mul_nonneg (by positivity) hρ0.le) hr.le
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hp]
    have k := mul_le_mul_of_nonneg_right (add_le_add_right hL (δ * ρ * √(1 - ρ))) hσ2.le
    linarith

end B0130

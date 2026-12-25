module

public import B0124.Partition.Banded
public import B0124.Partition.Borell

@[expose] public section

namespace B0124

open B0070 (ornsteinUhlenbeck noiseStability halfSpace)

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem gaussianTail_eq_one_sub_normalCdf (z : ℝ) : gaussianTail z = 1 - B0070.normalCdf z := by
  rw [gaussianTail, B0070.gaussianReal_real_eq_setIntegral measurableSet_Ioi,
    B0070.integral_Ioi_phi]

theorem setIntegral_Ioc_phi {t u : ℝ} (htu : t ≤ u) :
    ∫ s in Ioc t u, phi s = gaussianTail t - gaussianTail u := by
  rw [gaussianTail_eq, gaussianTail_eq, ← Ioc_union_Ioi_eq_Ioi htu,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi integrable_phi.integrableOn
      integrable_phi.integrableOn]
  ring

theorem exists_mul_sq_mul_exp_le_halfSpaceNoiseStability {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 1 ≤ t →
      c * gaussianTail t ^ 2 * exp (ρ / (1 + ρ) * t ^ 2) ≤
        B0070.halfSpaceNoiseStability ρ (gaussianTail t) := by
  have hρ : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ1, by linarith⟩
  have h1ρ : 0 < 1 + ρ := by linarith
  have hσ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 hσ2
  have hσsq : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt hσ2.le
  have hσ1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  set σ := √(1 - ρ ^ 2) with hσdef
  set l := (1 - ρ) / σ with hl
  set c' := -ρ / σ with hc'
  have hl1 : 1 ≤ l := by rw [hl, le_div_iff₀ hσ]; linarith
  have hc'0 : 0 < c' := div_pos (by linarith) hσ
  have hl2 : l ^ 2 = 1 - 2 * (ρ / (1 + ρ)) := by
    rw [hl, div_pow, hσsq]
    field_simp
    ring
  set κ := l * c' + c' ^ 2 / 2 with hκ
  refine ⟨exp (-κ) / (4 * (l + c')), by positivity, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := by linarith
  set X := (t - ρ * (t + 1 / t)) / σ with hX
  have hXeq : X = l * t + c' / t := by
    rw [hX, hl, hc']
    field_simp
    ring
  have hX1 : 1 ≤ X := by
    rw [hXeq]
    have : 0 < c' / t := div_pos hc'0 ht0
    nlinarith
  have hX0 : 0 < X := by linarith
  have hXle : X ≤ (l + c') * t := by
    rw [hXeq]
    have h1 : 1 ≤ t * t := one_le_mul_of_one_le_of_one_le ht ht
    have : c' / t ≤ c' * t := by
      rw [div_le_iff₀ ht0]
      nlinarith [mul_le_mul_of_nonneg_left h1 hc'0.le]
    nlinarith
  have hXsq : X ^ 2 ≤ l ^ 2 * t ^ 2 + 2 * l * c' + c' ^ 2 := by
    have h1 : X ^ 2 = l ^ 2 * t ^ 2 + 2 * l * c' + c' ^ 2 / t ^ 2 := by
      rw [hXeq]
      field_simp
      ring
    have h2 : c' ^ 2 / t ^ 2 ≤ c' ^ 2 := div_le_self (sq_nonneg _) (one_le_pow₀ ht)
    linarith
  have hexp : exp (ρ / (1 + ρ) * t ^ 2 - κ) ≤ exp ((t ^ 2 - X ^ 2) / 2) := by
    rw [exp_le_exp, hκ]
    nlinarith
  have hG : phi X / X ≤ 2 * gaussianTail X := phi_div_le_two_mul_gaussianTail hX1
  have hφX : phi X = phi t * exp ((t ^ 2 - X ^ 2) / 2) := phi_eq_mul_exp t X
  have hφt : t * gaussianTail t ≤ phi t := by
    have := gaussianTail_le_phi_div ht0
    rw [le_div_iff₀ ht0] at this
    linarith
  have hlc : 0 < l + c' := by linarith
  have key1 : gaussianTail t * exp (ρ / (1 + ρ) * t ^ 2 - κ) / (2 * (l + c')) ≤
      gaussianTail X := by
    have h1 : t * gaussianTail t * exp (ρ / (1 + ρ) * t ^ 2 - κ) ≤
        phi t * exp ((t ^ 2 - X ^ 2) / 2) :=
      mul_le_mul hφt hexp (exp_pos _).le (phi_nonneg t)
    have h2 : phi X / ((l + c') * t) ≤ phi X / X :=
      div_le_div_of_nonneg_left (phi_nonneg X) hX0 hXle
    calc gaussianTail t * exp (ρ / (1 + ρ) * t ^ 2 - κ) / (2 * (l + c')) =
        t * gaussianTail t * exp (ρ / (1 + ρ) * t ^ 2 - κ) / ((l + c') * t) / 2 := by
          field_simp
      _ ≤ phi t * exp ((t ^ 2 - X ^ 2) / 2) / ((l + c') * t) / 2 := by
          gcongr ?_ / _ / _
      _ = phi X / ((l + c') * t) / 2 := by rw [hφX]
      _ ≤ phi X / X / 2 := by gcongr ?_ / _
      _ ≤ gaussianTail X := by linarith
  have hF : B0070.halfSpaceNoiseStability ρ (gaussianTail t) =
      upperOrthantProbability ρ t t := by
    rw [gaussianTail_eq_one_sub_normalCdf, upperOrthantProbability_self hρ]
  rw [hF, upperOrthantProbability]
  have hφφ : ∀ s, B0070.phi s = phi s := fun s ↦ rfl
  have hf0 : ∀ s, 0 ≤ B0070.phi s * (1 - B0070.normalCdf ((t - ρ * s) / σ)) := fun s ↦
    mul_nonneg (B0070.phi_nonneg s) (by linarith [B0070.normalCdf_le_one ((t - ρ * s) / σ)])
  have hfc : Continuous fun s ↦ B0070.phi s * (1 - B0070.normalCdf ((t - ρ * s) / σ)) :=
    B0070.continuous_phi.mul (continuous_const.sub
      (B0070.continuous_normalCdf.comp (by fun_prop)))
  have hfint : Integrable fun s ↦ B0070.phi s * (1 - B0070.normalCdf ((t - ρ * s) / σ)) := by
    refine Integrable.mono' integrable_phi hfc.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 s), hφφ]
    have h := B0070.normalCdf_nonneg ((t - ρ * s) / σ)
    have hp := phi_nonneg s
    nlinarith
  have hGX : gaussianTail X = 1 - B0070.normalCdf X := gaussianTail_eq_one_sub_normalCdf X
  have htt : t ≤ t + 1 / t := by
    have : 0 < 1 / t := by positivity
    linarith
  have hmono : ∀ s ∈ Ioc t (t + 1 / t), phi s * gaussianTail X ≤
      B0070.phi s * (1 - B0070.normalCdf ((t - ρ * s) / σ)) := by
    intro s hs
    have h0 : t - ρ * s ≤ t - ρ * (t + 1 / t) := by nlinarith [hs.2]
    have : (t - ρ * s) / σ ≤ X := by
      rw [hX]
      exact div_le_div_of_nonneg_right h0 hσ.le
    have h := B0070.strictMono_normalCdf.monotone this
    rw [hφφ, hGX]
    exact mul_le_mul_of_nonneg_left (by linarith) (phi_nonneg s)
  have htail : gaussianTail (t + 1 / t) ≤ gaussianTail t / 2 := by
    have h := gaussianTail_add_le (x := t) (y := 1 / t) (by positivity)
    rw [show t * (1 / t) = 1 by field_simp] at h
    have he : exp (-1) ≤ 1 / 2 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
      linarith [add_one_le_exp (1 : ℝ)]
    calc gaussianTail (t + 1 / t) ≤ exp (-1) * gaussianTail t := h
      _ ≤ 1 / 2 * gaussianTail t := mul_le_mul_of_nonneg_right he (gaussianTail_nonneg t)
      _ = gaussianTail t / 2 := by ring
  have hGX0 : 0 ≤ gaussianTail X := gaussianTail_nonneg X
  calc exp (-κ) / (4 * (l + c')) * gaussianTail t ^ 2 * exp (ρ / (1 + ρ) * t ^ 2) =
      gaussianTail t * exp (ρ / (1 + ρ) * t ^ 2 - κ) / (2 * (l + c')) * (gaussianTail t / 2) := by
        rw [sub_eq_add_neg, exp_add]
        field_simp
        ring
    _ ≤ gaussianTail X * (gaussianTail t / 2) :=
        mul_le_mul_of_nonneg_right key1 (by linarith [gaussianTail_nonneg t])
    _ ≤ gaussianTail X * (gaussianTail t - gaussianTail (t + 1 / t)) :=
        mul_le_mul_of_nonneg_left (by linarith) hGX0
    _ = ∫ s in Ioc t (t + 1 / t), phi s * gaussianTail X := by
        rw [integral_mul_const, setIntegral_Ioc_phi htt]
        ring
    _ ≤ ∫ s in Ioc t (t + 1 / t), B0070.phi s * (1 - B0070.normalCdf ((t - ρ * s) / σ)) :=
        setIntegral_mono_on ((integrable_phi.mul_const _).integrableOn) hfint.integrableOn
          measurableSet_Ioc hmono
    _ ≤ ∫ s in Ioi t, B0070.phi s * (1 - B0070.normalCdf ((t - ρ * s) / σ)) :=
        setIntegral_mono_set hfint.integrableOn (Eventually.of_forall fun s ↦ hf0 s)
          (Eventually.of_forall fun x (hx : x ∈ Ioc t (t + 1 / t)) ↦ Ioc_subset_Ioi_self hx)

theorem mem_Icc_of_gaussianTail_eq {b q R t : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hbR : (log R + 1) ^ 2 ≤ 2 * b ^ 2) (ht : gaussianTail t = q)
    (hq1 : gaussianTail b / R ≤ q) (hq2 : q ≤ R * gaussianTail b) :
    t ∈ Icc (b - (log R + 1) / b) (b + log R / b) := by
  have hR0 : 0 < R := by linarith
  constructor
  · set y := -((log R + 1) / b) with hy
    have hy0 : y ≤ 0 := by
      have : 0 ≤ (log R + 1) / b := div_nonneg (by linarith [log_nonneg hR]) hb.le
      linarith
    have h := le_gaussianTail_add (x := b) hy0
    have hby : -(b * y) = log R + 1 := by
      rw [hy]
      field_simp
    have hy2 : y ^ 2 ≤ 2 := by
      rw [hy, neg_sq, div_pow, div_le_iff₀ (by positivity)]
      linarith
    have hexp : R ≤ exp (-(b * y) - y ^ 2 / 2) := by
      rw [hby]
      calc R = exp (log R) := (exp_log hR0).symm
        _ ≤ exp (log R + 1 - y ^ 2 / 2) := exp_le_exp.2 (by linarith)
    have h2 : gaussianTail t ≤ gaussianTail (b + y) := by
      rw [ht]
      nlinarith [gaussianTail_nonneg b]
    have h3 := strictAnti_gaussianTail.le_iff_ge.1 h2
    rw [hy] at h3
    linarith
  · have h := gaussianTail_add_le (x := b) (y := log R / b) (div_nonneg (log_nonneg hR) hb.le)
    rw [show b * (log R / b) = log R by field_simp, exp_neg, exp_log hR0] at h
    have h2 : gaussianTail (b + log R / b) ≤ gaussianTail t := by
      rw [ht]
      calc gaussianTail (b + log R / b) ≤ R⁻¹ * gaussianTail b := h
        _ = gaussianTail b / R := by ring
        _ ≤ q := hq1
    exact strictAnti_gaussianTail.le_iff_ge.1 h2

theorem normalBand_subset_normalBand {u : EuclideanSpace ℝ (Fin n)} {b t L M : ℝ} (hb : 0 < b)
    (ht : b ≤ 2 * t) (hbt : b * |t - b| ≤ M) :
    normalBand u t L ⊆ normalBand u b (2 * |L| + M) := by
  intro x hx
  simp only [normalBand, mem_ofPred_eq] at hx ⊢
  have ht0 : 0 < t := by linarith
  have h1 : |b * (⟪u, x⟫ - b)| ≤ b * |⟪u, x⟫ - t| + b * |t - b| := by
    rw [show b * (⟪u, x⟫ - b) = b * (⟪u, x⟫ - t) + b * (t - b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hb]
  have h2 : b * |⟪u, x⟫ - t| ≤ 2 * |t * (⟪u, x⟫ - t)| := by
    rw [abs_mul, abs_of_pos ht0]
    nlinarith [abs_nonneg (⟪u, x⟫ - t)]
  have h3 : |t * (⟪u, x⟫ - t)| ≤ |L| := hx.trans (le_abs_self L)
  linarith

theorem one_le_sum_noiseStability_of_isPartition {k : ℕ} {ρ : ℝ}
    {A : Fin k → Set (EuclideanSpace ℝ (Fin 0))} (hA : IsPartition A) :
    1 ≤ ∑ i, noiseStability ρ (A i) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 0)) ∈ ⋃ i, A i := by
    rw [hA.2.2]
    exact mem_univ _
  obtain ⟨i, hi⟩ := mem_iUnion.1 h0
  have huniv : A i = univ := eq_univ_of_forall fun x ↦ by
    rwa [show x = 0 from PiLp.ext fun j ↦ j.elim0]
  have h1 : noiseStability ρ (A i) = 1 := by
    rw [huniv]
    simp [noiseStability, ornsteinUhlenbeck]
  rw [← h1]
  exact Finset.single_le_sum (fun j _ ↦ noiseStability_nonneg_of_measurableSet (hA.1 j))
    (Finset.mem_univ i)


theorem exists_le_sum_noiseStability_of_smallSetBandConcentration
    (hE : Statements.SmallSetBandConcentration) {ρ : ℝ} (hρ1 : -1 < ρ) (hρ0 : ρ < 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∀ k d : ℕ, k₀ ≤ k → ∀ A : Fin k → Set (EuclideanSpace ℝ (Fin d)), IsPartition A →
      (1 - ε) * simplexConstant ρ k ≤ ∑ i, noiseStability ρ (A i) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hρI : ρ ∈ Ioo (-1 : ℝ) 1 := ⟨hρ1, by linarith⟩
  have hlam : ρ / (1 + ρ) < 0 := div_neg_of_neg_of_pos hρ0 h1ρ
  have hσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hΓ : 0 < Gamma (1 / (1 + ρ)) := Gamma_pos_of_pos (one_div_pos.2 h1ρ)
  set lam := ρ / (1 + ρ) with hlamdef
  set σ := √(1 - ρ ^ 2) with hσdef
  set Γa := Gamma (1 / (1 + ρ)) with hΓadef
  obtain ⟨εd, hεd, hD⟩ := le_sum_noiseStability_of_measureReal_diff_normalBand_le ρ hρ1 hρ0 ε hε
  obtain ⟨c₀, hc₀, hF⟩ := exists_mul_sq_mul_exp_le_halfSpaceNoiseStability hρ1 hρ0
  set R := max 1 (max (4 / εd) (8 * Γa ^ 2 / (σ * c₀ * εd))) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := by linarith
  have hRa : 4 / εd ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRb : 8 * Γa ^ 2 / (σ * c₀ * εd) ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hlogR : 0 ≤ log R := log_nonneg hR1
  set c₁ := c₀ * exp (lam * (2 * log R + 1)) / R ^ 2 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  set C₁ := max 1 (8 * Γa ^ 2 * R / (σ * c₁ * εd)) with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁0 : 0 < C₁ := by linarith
  have hC₁b : 8 * Γa ^ 2 * R / (σ * c₁ * εd) ≤ C₁ := le_max_right _ _
  obtain ⟨L', p₀, hp₀, hL'⟩ := hE ρ hρ1 hρ0 C₁ (εd / 4) (by positivity)
  set L := 2 * |L'| + (log R + 1) with hL
  have hL0 : 0 < L := by positivity
  obtain ⟨k₃, hk₃⟩ := hD L hL0
  have hex : ∀ k : ℕ, ∃ b, 2 ≤ k → gaussianTail b = 1 / k := fun k ↦ by
    by_cases hk : 2 ≤ k
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      obtain ⟨b, -, hb⟩ := exists_gaussianTail_eq (q := 1 / k) (by positivity)
        (div_le_div_of_nonneg_left zero_le_one two_pos hk')
      exact ⟨b, fun _ ↦ hb⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose bs hbs using hex
  have hm : 0 < min p₀ (1 / 2) := lt_min hp₀ (by norm_num)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((((tendsto_threshold hbs).eventually_ge_atTop
    (2 + 2 * (log R + 1))).and ((tendsto_simplexConstant_ratio hρ1 (by linarith) hbs).eventually
      (eventually_ge_nhds (show (1 : ℝ) / 2 < 1 by norm_num)))).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (R / min p₀ (1 / 2) + 2 * Γa ^ 2 / σ + 2)))
  refine ⟨max k₀ k₃, fun k d hk A hA ↦ ?_⟩
  obtain ⟨⟨hbk, hratio⟩, hkbig⟩ := hk₀ k (le_of_max_le_left hk)
  have hRm : 0 ≤ R / min p₀ (1 / 2) := by positivity
  have hΓσ : 0 ≤ 2 * Γa ^ 2 / σ := by positivity
  have hk2' : (2 : ℝ) ≤ k := by linarith
  have hk2 : 2 ≤ k := by exact_mod_cast hk2'
  have hk0 : (0 : ℝ) < k := by linarith
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have hb : gaussianTail (bs k) = 1 / k := hbs k hk2
  set b := bs k with hbdef
  set p := (1 : ℝ) / k with hp
  have hp0 : 0 < p := by positivity
  have hb2 : 2 ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hbL : 2 * (log R + 1) ≤ b := by linarith
  have hbb : b ≤ b ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hb0.le (by linarith)
  have hbsq : 2 * (log R + 1) ≤ b ^ 2 := by linarith
  have hbR : (log R + 1) ^ 2 ≤ 2 * b ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) (show log R + 1 ≤ b by linarith) 2
    linarith [sq_nonneg b]
  set K := exp (lam * b ^ 2) with hK
  have hK0 : 0 < K := exp_pos _
  have hK1 : K ≤ 1 := exp_le_one_iff.2 (mul_nonpos_iff.2 (Or.inr ⟨hlam.le, sq_nonneg b⟩))
  set M := 2 * (Γa ^ 2 * K * p / σ) with hM
  have hcpos := simplexConstant_pos hρ1 (by linarith) hk2
  have hratio' : 1 / 2 ≤ Γa ^ 2 * K / (σ * k) / simplexConstant ρ k := hratio
  have hck : simplexConstant ρ k ≤ M := by
    rw [le_div_iff₀ hcpos] at hratio'
    have : Γa ^ 2 * K / (σ * k) = Γa ^ 2 * K * p / σ := by
      rw [hp]
      field_simp
    linarith
  by_cases hS : M ≤ ∑ i, noiseStability ρ (A i)
  · calc (1 - ε) * simplexConstant ρ k ≤ simplexConstant ρ k := by linarith [mul_pos hε hcpos]
      _ ≤ M := hck
      _ ≤ _ := hS
  have hS' : ∑ i, noiseStability ρ (A i) < M := not_le.1 hS
  have hM1 : M < 1 := by
    have h1 : Γa ^ 2 * K * p / σ ≤ Γa ^ 2 * p / σ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (sq_nonneg _) hK1) hp0.le) hσ.le
    have h2 : 2 * Γa ^ 2 / σ < k := by linarith
    have h3 : 2 * (Γa ^ 2 * p / σ) < 1 := by
      rw [div_lt_iff₀ hσ] at h2
      rw [hp, show 2 * (Γa ^ 2 * (1 / (k : ℝ)) / σ) = 2 * Γa ^ 2 / (σ * k) by field_simp,
        div_lt_one (by positivity)]
      linarith
    linarith
  have hd : d ≠ 0 := by
    rintro rfl
    have := one_le_sum_noiseStability_of_isPartition (ρ := ρ) hA
    linarith
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, by simp⟩
  have hRp : R * p ≤ min p₀ (1 / 2) := by
    have h1 : R / min p₀ (1 / 2) ≤ k := by linarith
    rw [div_le_iff₀ hm] at h1
    rw [hp, mul_one_div, div_le_iff₀ hk0]
    linarith
  have hRp0 : R * p ≤ p₀ := hRp.trans (min_le_left _ _)
  have hRp1 : R * p ≤ 1 / 2 := hRp.trans (min_le_right _ _)
  have hpR : p / R ≤ R * p := by
    rw [div_le_iff₀ hR0]
    have := le_mul_of_one_le_left hp0.le (one_le_mul_of_one_le_of_one_le hR1 hR1)
    linarith
  obtain ⟨tR, -, htR⟩ := exists_gaussianTail_eq (q := R * p) (by positivity) hRp1
  have htRI := mem_Icc_of_gaussianTail_eq hb0 hR1 hbR htR (by rw [hb]; exact hpR) (by rw [hb])
  have hlb : (log R + 1) / b ≤ b / 2 := by
    rw [div_le_iff₀ hb0]
    linarith
  have htR1 : 1 ≤ tR := by linarith [htRI.1]
  have htRb : tR ≤ b := by
    refine strictAnti_gaussianTail.le_iff_ge.1 ?_
    rw [hb, htR]
    exact le_mul_of_one_le_left hp0.le hR1
  have hFR : c₀ * (R * p) ^ 2 * K ≤ B0070.halfSpaceNoiseStability ρ (R * p) := by
    have h := hF tR htR1
    rw [htR, ← hlamdef] at h
    refine le_trans ?_ h
    have h2 : lam * b ^ 2 ≤ lam * tR ^ 2 := by
      have : tR ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) htRb 2
      exact mul_le_mul_of_nonpos_left this hlam.le
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 h2) (by positivity)
  set α := 1 / (c₀ * R * p * K) + R / (C₁ * c₁ * p * K) with hα
  have hα1 : 0 ≤ 1 / (c₀ * R * p * K) := by positivity
  have hα2 : 0 ≤ R / (C₁ * c₁ * p * K) := by positivity
  have hα0 : 0 ≤ α := by linarith
  have hcell : ∀ i, ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i \ normalBand u b L) ≤
        εd / 4 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) + p / R +
          α * noiseStability ρ (A i) := by
    intro i
    set q := (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) with hq
    have hq0 : 0 ≤ q := measureReal_nonneg
    have hq1 : q ≤ 1 := measureReal_le_one
    have hSi : 0 ≤ noiseStability ρ (A i) := noiseStability_nonneg_of_measurableSet (hA.1 i)
    have hFS : B0070.halfSpaceNoiseStability ρ q ≤ noiseStability ρ (A i) :=
      halfSpaceNoiseStability_le_noiseStability (hA.1 i) ⟨hρ1, hρ0.le⟩
    have hdiff : ∀ u, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i \ normalBand u b L) ≤
        q := fun u ↦ measureReal_mono sdiff_subset
    have hpR0 : 0 ≤ p / R := by positivity
    have hεq : 0 ≤ εd / 4 * q := by positivity
    have hαS : 0 ≤ α * noiseStability ρ (A i) := mul_nonneg hα0 hSi
    by_cases hsmall : q < p / R
    · exact ⟨e, he, by linarith [hdiff e]⟩
    by_cases hlarge : R * p < q
    · refine ⟨e, he, ?_⟩
      have hq0' : 0 < q := by linarith [mul_pos hR0 hp0]
      have hθ0 : 0 ≤ R * p / q := by positivity
      have hθ1 : R * p / q ≤ 1 := by
        rw [div_le_one hq0']
        exact hlarge.le
      have hF0 : B0070.halfSpaceNoiseStability ρ 0 = 0 :=
        B0070.halfSpaceNoiseStability_of_nonpos le_rfl ρ
      have hconv := (convexOn_halfSpaceNoiseStability hρI).2
        (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩) (show q ∈ Icc 0 1 from ⟨hq0, hq1⟩)
        (show 0 ≤ 1 - R * p / q by linarith) hθ0 (show 1 - R * p / q + R * p / q = 1 by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, hF0] at hconv
      rw [div_mul_cancel₀ _ hq0'.ne'] at hconv
      have h1 : c₀ * (R * p) ^ 2 * K ≤ R * p / q * noiseStability ρ (A i) :=
        hFR.trans (hconv.trans (mul_le_mul_of_nonneg_left hFS hθ0))
      rw [div_mul_eq_mul_div, le_div_iff₀ hq0'] at h1
      have h2 : q ≤ 1 / (c₀ * R * p * K) * noiseStability ρ (A i) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        have h3 : R * p * (q * (c₀ * R * p * K)) ≤ R * p * noiseStability ρ (A i) := by
          linarith [h1]
        exact le_of_mul_le_mul_left h3 (by positivity)
      have h3 : 1 / (c₀ * R * p * K) * noiseStability ρ (A i) ≤ α * noiseStability ρ (A i) :=
        mul_le_mul_of_nonneg_right (by linarith) hSi
      linarith [hdiff e]
    have hsmall' : p / R ≤ q := not_lt.1 hsmall
    have hlarge' : q ≤ R * p := not_lt.1 hlarge
    have hq0' : 0 < q := lt_of_lt_of_le (by positivity) hsmall'
    obtain ⟨t, -, ht⟩ := exists_gaussianTail_eq (q := q) hq0' (hlarge'.trans hRp1)
    have htI := mem_Icc_of_gaussianTail_eq hb0 hR1 hbR ht (by rw [hb]; exact hsmall')
      (by rw [hb]; exact hlarge')
    have ht2 : b ≤ 2 * t := by linarith [htI.1]
    have ht1 : 1 ≤ t := by linarith [htI.1]
    have htb : b * |t - b| ≤ log R + 1 := by
      have h1 : t - b ≤ (log R + 1) / b := by
        have : log R / b ≤ (log R + 1) / b := div_le_div_of_nonneg_right (by linarith) hb0.le
        linarith [htI.2]
      have h2 : b - t ≤ (log R + 1) / b := by linarith [htI.1]
      calc b * |t - b| ≤ b * ((log R + 1) / b) :=
            mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨h1, h2⟩) hb0.le
        _ = log R + 1 := by field_simp
    have hFq : c₁ * p ^ 2 * K ≤ B0070.halfSpaceNoiseStability ρ q := by
      have h := hF t ht1
      rw [ht, ← hlamdef] at h
      refine le_trans ?_ h
      have ht0 : 0 ≤ t := by linarith
      have hlR : log R / b ≤ 1 := by
        rw [div_le_one hb0]
        linarith
      have htsq : t ^ 2 ≤ b ^ 2 + (2 * log R + 1) := by
        have h3 : t ^ 2 ≤ (b + log R / b) ^ 2 := pow_le_pow_left₀ ht0 htI.2 2
        have h4 : (b + log R / b) ^ 2 = b ^ 2 + 2 * log R + (log R / b) ^ 2 := by
          field_simp
          ring
        have h5 : (log R / b) ^ 2 ≤ 1 := by
          exact pow_le_one₀ (div_nonneg hlogR hb0.le) hlR
        linarith
      have he : K * exp (lam * (2 * log R + 1)) ≤ exp (lam * t ^ 2) := by
        rw [hK, ← exp_add, exp_le_exp]
        have := mul_le_mul_of_nonpos_left htsq hlam.le
        linarith
      have hq2 : (p / R) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ (by positivity) hsmall' 2
      calc c₁ * p ^ 2 * K = c₀ * (p / R) ^ 2 * (K * exp (lam * (2 * log R + 1))) := by
            rw [hc₁, div_pow]
            ring
        _ ≤ c₀ * q ^ 2 * exp (lam * t ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq2 hc₀.le) he
              (mul_pos hK0 (exp_pos _)).le (by positivity)
    by_cases hstab : noiseStability ρ (A i) ≤ C₁ * B0070.halfSpaceNoiseStability ρ q
    · have hqp : q ≤ p₀ := hlarge'.trans hRp0
      obtain ⟨u, hu, hu'⟩ := hL' d (A i) t (hA.1 i) hq0' hqp ht (fun w hw ↦ by
        rw [noiseStability_halfSpace_of_mem_Ioo hw t hρI,
          B0070.stdGaussian_real_halfSpace hw, ← gaussianTail_eq_one_sub_normalCdf, ht]
        exact hstab)
      refine ⟨u, hu, ?_⟩
      have hsub : A i \ normalBand u b L ⊆ A i \ normalBand u t L' :=
        sdiff_subset_sdiff_right (normalBand_subset_normalBand hb0 ht2 htb)
      calc (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i \ normalBand u b L) ≤
          (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i \ normalBand u t L') :=
            measureReal_mono hsub
        _ ≤ εd / 4 * q := hu'
        _ ≤ _ := by linarith
    · have hst : C₁ * B0070.halfSpaceNoiseStability ρ q < noiseStability ρ (A i) :=
        not_le.1 hstab
      refine ⟨e, he, ?_⟩
      have h1 : C₁ * (c₁ * p ^ 2 * K) < noiseStability ρ (A i) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hFq hC₁0.le) hst
      have h2 : q ≤ R / (C₁ * c₁ * p * K) * noiseStability ρ (A i) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h3 := mul_le_mul_of_nonneg_right hlarge'
          (show 0 ≤ C₁ * c₁ * p * K by positivity)
        have h4 := mul_lt_mul_of_pos_left h1 hR0
        linarith
      have h3 : R / (C₁ * c₁ * p * K) * noiseStability ρ (A i) ≤ α * noiseStability ρ (A i) :=
        mul_le_mul_of_nonneg_right (by linarith) hSi
      linarith [hdiff e]
  choose u hu hub using hcell
  have hsumq : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) = 1 := by
    rw [← measureReal_iUnion_fintype hA.2.1 hA.1, hA.2.2, probReal_univ]
  have hαM : α * M = 2 * Γa ^ 2 / (σ * c₀ * R) + 2 * Γa ^ 2 * R / (σ * C₁ * c₁) := by
    rw [hα, hM]
    field_simp
  have ht1 : 2 * Γa ^ 2 / (σ * c₀ * R) ≤ εd / 4 := by
    rw [div_le_iff₀ (by positivity)] at hRb
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht2 : 2 * Γa ^ 2 * R / (σ * C₁ * c₁) ≤ εd / 4 := by
    rw [div_le_iff₀ (by positivity)] at hC₁b
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht3 : 1 / R ≤ εd / 4 := by
    rw [div_le_iff₀ hεd] at hRa
    rw [div_le_div_iff₀ hR0 (by norm_num)]
    linarith
  have hsum : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i \ normalBand (u i) b L) ≤
      εd := by
    calc ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i \ normalBand (u i) b L) ≤
        ∑ i, (εd / 4 * (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) + p / R +
          α * noiseStability ρ (A i)) := Finset.sum_le_sum fun i _ ↦ hub i
      _ = εd / 4 * ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin d))).real (A i) + k * (p / R) +
          α * ∑ i, noiseStability ρ (A i) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ εd / 4 + 1 / R + α * M := by
        rw [hsumq]
        have h1 : (k : ℝ) * (p / R) = 1 / R := by
          rw [hp]
          field_simp
        have h2 := mul_le_mul_of_nonneg_left hS'.le hα0
        linarith
      _ ≤ εd := by linarith
  exact hk₃ k d A u b (le_of_max_le_right hk) hA hu hb hsum

theorem simplexAsymptoticOptimality_of_smallSetBandConcentration
    (hE : Statements.SmallSetBandConcentration) : Statements.SimplexAsymptoticOptimality := by
  intro ρ hρ1 hρ0 ε hε
  obtain ⟨k₁, hk₁⟩ := abs_sum_noiseStability_simplexCell_sub_le ρ hρ1 (by linarith) ε hε
  obtain ⟨k₂, hk₂⟩ := exists_le_sum_noiseStability_of_smallSetBandConcentration hE hρ1 hρ0 hε
  refine ⟨max k₁ k₂, fun k d hk ↦ ⟨hk₂ k d (le_of_max_le_right hk), fun hkd ↦ ?_⟩⟩
  exact hk₁ k d (le_of_max_le_left hk) hkd

end B0124

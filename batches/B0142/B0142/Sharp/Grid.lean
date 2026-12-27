module

public import B0142.Sharp.FiniteLabels
public import B0142.Sharp.Minkowski
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

theorem covarianceHSNorm_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {V : Ω → H} {ρ : ℝ} (hV : ∀ ω, ‖V ω‖ ≤ ρ) :
    covarianceHSNorm P V ≤ 4 * ρ ^ 2 := by
  have hc : ‖∫ x, V x ∂P‖ ≤ ρ := by
    have := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ hV)
    rwa [probReal_univ, mul_one] at this
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hc
  have hb : ∀ ω ω', ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫ ^ 2 ≤ 16 * ρ ^ 4 := by
    intro ω ω'
    have h1 : ‖V ω - ∫ x, V x ∂P‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith [hV ω])
    have h2 : ‖V ω' - ∫ x, V x ∂P‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith [hV ω'])
    have h3 := abs_real_inner_le_norm (V ω - ∫ x, V x ∂P) (V ω' - ∫ x, V x ∂P)
    have h4 : |⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫| ≤ 2 * ρ * (2 * ρ) :=
      h3.trans (mul_le_mul h1 h2 (norm_nonneg _) (by linarith))
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫]
  have hin : ∀ ω, ∫ ω', ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫ ^ 2 ∂P ≤ 16 * ρ ^ 4 :=
    fun ω ↦ by
      have := integral_mono_of_nonneg (μ := P) (ae_of_all _ fun ω' ↦ sq_nonneg _)
        (integrable_const (16 * ρ ^ 4)) (ae_of_all _ (hb ω))
      rwa [integral_const, probReal_univ, one_smul] at this
  have hout := integral_mono_of_nonneg (μ := P)
    (ae_of_all _ fun ω ↦ integral_nonneg fun ω' ↦ sq_nonneg _)
    (integrable_const (16 * ρ ^ 4)) (ae_of_all _ hin)
  rw [integral_const, probReal_univ, one_smul] at hout
  unfold covarianceHSNorm
  calc √(∫ ω, ∫ ω', ⟪V ω - ∫ x, V x ∂P, V ω' - ∫ x, V x ∂P⟫ ^ 2 ∂P ∂P) ≤ √(16 * ρ ^ 4) :=
        Real.sqrt_le_sqrt hout
    _ = 4 * ρ ^ 2 := by
      rw [show 16 * ρ ^ 4 = (4 * ρ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]

theorem cast_floor_index {β x : ℝ} (hβ : 0 < β) {N : ℕ} (hx : |x| ≤ N * β) :
    (((min (⌊x / β⌋ + N).toNat (2 * N) : ℕ) : ℝ) - N) = ⌊x / β⌋ := by
  have hx' := abs_le.1 hx
  have hl : (-(N : ℤ) : ℝ) ≤ x / β := by
    rw [le_div_iff₀ hβ]
    push_cast
    linarith
  have hu : x / β ≤ ((N : ℤ) : ℝ) := by
    rw [div_le_iff₀ hβ]
    push_cast
    linarith
  have h1 : -(N : ℤ) ≤ ⌊x / β⌋ := Int.le_floor.2 (by push_cast; exact hl)
  have h2 : ⌊x / β⌋ ≤ (N : ℤ) := Int.cast_le.1 ((Int.floor_le _).trans hu)
  have h3 : ((⌊x / β⌋ + N).toNat : ℤ) = ⌊x / β⌋ + N := Int.toNat_of_nonneg (by omega)
  have h4 : (⌊x / β⌋ + N).toNat ≤ 2 * N := by omega
  rw [min_eq_left h4]
  have h5 := congrArg (fun t : ℤ ↦ (t : ℝ)) h3
  push_cast at h5
  rw [h5]
  ring

theorem varianceCondExp_le_bounded {K : ℕ} {ρ η : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η) {ψ : ℝ → ℝ}
    (hψm : Measurable ψ) (hψ1 : ∀ s, 0 < s → s ≤ 2 → (s - 1) ^ 2 / 4 ≤ ψ s)
    (hψ2 : ∀ s, 2 ≤ s → s / 8 ≤ ψ s)
    (hψ3 : ∀ s, |s - 1| ≤ 1 / 2 → |ψ s - (s - 1) ^ 2 / 2| ≤ 4 * |s - 1| ^ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (d : ℕ) (Ω α : Type) [MeasurableSpace Ω] [MeasurableSpace α]
      (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → α) (G : Ω → EuclideanSpace ℝ (Fin d))
      (χ : α → EuclideanSpace ℝ (Fin d)) (f : α → EuclideanSpace ℝ (Fin K)),
      Measurable T → Measurable G → Measurable χ → Measurable f →
      P.map G = stdGaussian (EuclideanSpace ℝ (Fin d)) → IndepFun G T P →
      (∀ τ, ‖f τ‖ ≤ ρ) →
      Integrable (fun y ↦ ψ (marginalDensity P (fun ω ↦ χ (T ω)) y))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) →
      ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ≤
        δ →
      varianceCondExp P (fun ω ↦ f (T ω)) (fun ω ↦ χ (T ω) + G ω) ≤
        2 * √(∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) * covarianceHSNorm P (fun ω ↦ f (T ω)) +
        η * √(∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  set r : ℝ := √K * (ρ + 1) with hr
  set c : ℝ := √(2 * K * (ρ ^ 2 + r ^ 2)) with hc
  set θ : ℝ := min 1 (η / (32 * (ρ ^ 2 + 1))) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (by positivity)
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθη : θ * (32 * (ρ ^ 2 + 1)) ≤ η := by
    have := min_le_right 1 (η / (32 * (ρ ^ 2 + 1)))
    rw [← hθ] at this
    rwa [le_div_iff₀ (by positivity)] at this
  set β : ℝ := min 1 (min (η / (16 * (c + 1))) (η * θ / (2 ^ 45 * (K + 1)))) with hβ
  have hβ0 : 0 < β := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hβ1 : β ≤ 1 := min_le_left _ _
  have hβc : β * (16 * (c + 1)) ≤ η := by
    have : β ≤ η / (16 * (c + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hβθ : β * (2 ^ 45 * (K + 1)) ≤ η * θ := by
    have : β ≤ η * θ / (2 ^ 45 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  set N : ℕ := ⌈ρ / β⌉₊ with hN
  have hNβ : ρ ≤ N * β := by
    have := Nat.le_ceil (ρ / β)
    rwa [div_le_iff₀ hβ0] at this
  have hNβ' : (N : ℝ) * β ≤ ρ + 1 := by
    have := Nat.ceil_lt_add_one (div_nonneg hρ hβ0.le)
    rw [← hN] at this
    have h2 : (N : ℝ) * β < (ρ / β + 1) * β := mul_lt_mul_of_pos_right this hβ0
    rw [add_mul, div_mul_cancel₀ _ hβ0.ne', one_mul] at h2
    linarith
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := varianceCondExp_le_of_finite_labels (n := (2 * N + 1) ^ K) (r := r)
    (η := η / 8) (by positivity) hψm hψ1 hψ2 hψ3
  refine ⟨min δ₁ (1 / 64), lt_min hδ₁ (by norm_num), ?_⟩
  intro d Ω α _ _ P _ T G χ f hT hG hχ hf hGlaw hind hfρ hψi hJδ
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d)) with hγ
  set J := ∫ y, ψ (marginalDensity P (fun ω ↦ χ (T ω)) y) ∂γ with hJ
  set Y : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ χ (T ω) + G ω with hY
  have hJ0 : 0 ≤ J := integral_nonneg fun y ↦
    nonneg_of_divergence_bounds hψ1 hψ2 (marginalDensity_pos (hχ.comp hT) y)
  have hJ64 : J ≤ 1 / 64 := hJδ.trans (min_le_right _ _)
  have hJδ₁ : J ≤ δ₁ := hJδ.trans (min_le_left _ _)
  have hs0 : 0 ≤ √J := Real.sqrt_nonneg J
  have hJs : J ≤ √J := by
    have h1 : √J ≤ 1 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have := Real.mul_self_sqrt hJ0
    nlinarith
  have hr0 : 0 ≤ r := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  set idx : ℝ → Fin (2 * N + 1) := fun x ↦ ⟨min (⌊x / β⌋ + N).toNat (2 * N), by omega⟩
    with hidx
  set b : α → Fin ((2 * N + 1) ^ K) := fun τ ↦ finFunctionFinEquiv fun a ↦ idx (f τ a) with hb
  set w : Fin ((2 * N + 1) ^ K) → EuclideanSpace ℝ (Fin K) := fun i ↦
    toLp 2 fun a ↦ β * (((finFunctionFinEquiv.symm i a : ℕ) : ℝ) - N) with hw
  have hcoord : ∀ τ a, |f τ a| ≤ N * β := fun τ a ↦ by
    have := PiLp.norm_apply_le (f τ) a
    rw [Real.norm_eq_abs] at this
    exact this.trans ((hfρ τ).trans hNβ)
  have hwb : ∀ τ a, w (b τ) a = β * ⌊f τ a / β⌋ := fun τ a ↦ by
    simp only [hw, hb, Equiv.symm_apply_apply, PiLp.toLp_apply, hidx]
    rw [cast_floor_index hβ0 (hcoord τ a)]
  have hwn : ∀ i, ‖w i‖ ≤ r := fun i ↦ by
    have hcomp : ∀ a, |w i a| ≤ ρ + 1 := fun a ↦ by
      simp only [hw, PiLp.toLp_apply]
      have hj := (finFunctionFinEquiv.symm i a).isLt
      have hj' : ((finFunctionFinEquiv.symm i a : ℕ) : ℝ) ≤ 2 * N := by
        exact_mod_cast (by omega : (finFunctionFinEquiv.symm i a : ℕ) ≤ 2 * N)
      have hj0 : (0 : ℝ) ≤ ((finFunctionFinEquiv.symm i a : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_mul, abs_of_pos hβ0]
      have h1 : |((finFunctionFinEquiv.symm i a : ℕ) : ℝ) - N| ≤ N :=
        abs_le.2 ⟨by linarith, by linarith⟩
      have h2 := mul_le_mul_of_nonneg_left h1 hβ0.le
      linarith
    rw [EuclideanSpace.norm_eq, hr]
    calc √(∑ a, ‖w i a‖ ^ 2) ≤ √(∑ _a : Fin K, (ρ + 1) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcomp a) 2)
      _ = √K * (ρ + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by linarith)]
  have hidxm : Measurable idx := by
    have h1 : Measurable fun x : ℝ ↦ ⌊x / β⌋ :=
      Int.measurable_floor.comp (measurable_id.div_const β)
    exact (Measurable.of_discrete (f := fun z : ℤ ↦
      (⟨min (z + N).toNat (2 * N), by omega⟩ : Fin (2 * N + 1)))).comp h1
  have hbm : Measurable b := by
    have h1 : Measurable fun τ ↦ fun a ↦ idx (f τ a) := Measurable.of_eval fun a ↦ by
      exact hidxm.comp ((EuclideanSpace.proj a).continuous.measurable.comp hf)
    exact Measurable.of_discrete.comp h1
  have hwm : Measurable w := Measurable.of_discrete
  set u : Fin K → α → ℝ := fun a τ ↦ w (b τ) a with hu
  set e : Fin K → α → ℝ := fun a τ ↦ f τ a - w (b τ) a with he
  have hum : ∀ a, Measurable (u a) := fun a ↦
    (EuclideanSpace.proj a).continuous.measurable.comp (hwm.comp hbm)
  have hem : ∀ a, Measurable (e a) := fun a ↦
    ((EuclideanSpace.proj a).continuous.measurable.comp hf).sub (hum a)
  have he0 : ∀ a τ, 0 ≤ e a τ := fun a τ ↦ by
    simp only [he, hwb]
    have := Int.floor_le (f τ a / β)
    rw [le_div_iff₀ hβ0] at this
    linarith
  have heβ : ∀ a τ, e a τ ≤ β := fun a τ ↦ by
    simp only [he, hwb]
    have := Int.lt_floor_add_one (f τ a / β)
    rw [div_lt_iff₀ hβ0] at this
    linarith
  have hub : ∀ a τ, |u a τ| ≤ r + 1 := fun a τ ↦ by
    have := PiLp.norm_apply_le (w (b τ)) a
    rw [Real.norm_eq_abs] at this
    simp only [hu]
    exact this.trans ((hwn _).trans (by linarith))
  have heb : ∀ a τ, |e a τ| ≤ r + 1 := fun a τ ↦
    abs_le.2 ⟨by linarith [he0 a τ], by linarith [heβ a τ]⟩
  have hβne : β ≠ 0 := hβ0.ne'
  have hint : ∀ (g : Ω → ℝ) (c : ℝ), (∀ ω, 0 ≤ g ω) → (∀ ω, g ω ≤ c) → ∫ ω, g ω ∂P ≤ c :=
    fun g c h0 h1 ↦ by
      have := integral_mono_of_nonneg (μ := P) (ae_of_all _ h0) (integrable_const c)
        (ae_of_all _ h1)
      rwa [integral_const, probReal_univ, one_smul] at this
  have herr : ∀ a, varianceCondExp P (fun ω ↦ e a (T ω)) Y ≤ β ^ 2 * (2 ^ 41 * (√J + J)) := by
    intro a
    have hq0 : ∀ τ, 0 ≤ e a τ / β := fun τ ↦ div_nonneg (he0 a τ) hβ0.le
    have hq1 : ∀ τ, e a τ / β ≤ 1 := fun τ ↦ (div_le_one hβ0).2 (heβ a τ)
    have hqb : ∀ τ, |e a τ / β| ≤ 1 := fun τ ↦ abs_le.2 ⟨by linarith [hq0 τ], hq1 τ⟩
    have he' : (fun ω ↦ e a (T ω)) = fun ω ↦ β * ((fun τ ↦ e a τ / β) (T ω)) := by
      funext ω
      field_simp
    have h1 : varianceCondExp P (fun ω ↦ e a (T ω)) Y =
        β ^ 2 * varianceCondExp P (fun ω ↦ e a (T ω) / β) Y := by
      rw [he']
      exact varianceCondExp_const_mul hT hG hχ hGlaw hind (w := fun τ ↦ e a τ / β)
        ((hem a).div_const β) hqb β
    have h2 := varianceCondExp_le_of_unit hT hG hχ hGlaw hind hψm hψ1 hψ2 hψi hJ64
      (w := fun τ ↦ e a τ / β) ((hem a).div_const β) hq0 hq1
    have h3 : ∫ ω, e a (T ω) / β ∂P ≤ 1 := hint _ 1 (fun ω ↦ hq0 _) fun ω ↦ hq1 _
    have h4 : (∫ ω, e a (T ω) / β ∂P) * √J ≤ √J :=
      (mul_le_mul_of_nonneg_right h3 hs0).trans_eq (one_mul _)
    have h5 : 2 ^ 41 * ((∫ ω, e a (T ω) / β ∂P) * √J + J) ≤ 2 ^ 41 * (√J + J) := by linarith
    rw [h1]
    exact mul_le_mul_of_nonneg_left (h2.trans h5) (sq_nonneg β)
  have hstep : ∀ a, varianceCondExp P (fun ω ↦ f (T ω) a) Y ≤
      (1 + θ) * varianceCondExp P (fun ω ↦ u a (T ω)) Y +
        (1 + 1 / θ) * (β ^ 2 * (2 ^ 41 * (√J + J))) := by
    intro a
    have hfe : (fun ω ↦ f (T ω) a) = fun ω ↦ u a (T ω) + e a (T ω) := by
      funext ω
      simp only [hu, he]
      ring
    rw [hfe]
    refine (varianceCondExp_add_le hT hG hχ hGlaw hind (hum a) (hem a) (hub a) (heb a)
      hθ0).trans ?_
    have := mul_le_mul_of_nonneg_left (herr a) (by positivity : (0 : ℝ) ≤ 1 + 1 / θ)
    linarith
  have hsumV := varianceCondExp_eq_sum_coord hT hG hχ hGlaw hind hf hfρ
  have hsumW := varianceCondExp_eq_sum_coord hT hG hχ hGlaw hind (f := fun τ ↦ w (b τ))
    (hwm.comp hbm) (fun τ ↦ hwn (b τ))
  have hRV : varianceCondExp P (fun ω ↦ f (T ω)) Y ≤
      (1 + θ) * varianceCondExp P (fun ω ↦ w (b (T ω))) Y +
        K * ((1 + 1 / θ) * (β ^ 2 * (2 ^ 41 * (√J + J)))) := by
    rw [hsumV, hsumW, Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ ↦ hstep a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hRW := hδ₁' d Ω P (fun ω ↦ b (T ω)) (fun ω ↦ χ (T ω)) G (EuclideanSpace ℝ (Fin K)) w
    (hbm.comp hT) (hχ.comp hT) hG hGlaw (hind.comp measurable_id (hbm.prodMk hχ)) hwn hψi hJδ₁
  rw [show ((fun ω ↦ χ (T ω)) + G) = Y from rfl] at hRW
  have hcov := abs_covarianceHSNorm_sub_le (P := P) (V := fun ω ↦ f (T ω))
    (W := fun ω ↦ w (b (T ω))) (hf.comp hT).stronglyMeasurable
    ((hwm.comp hbm).comp hT).stronglyMeasurable (C := max ρ r)
    (fun ω ↦ (hfρ _).trans (le_max_left _ _)) (fun ω ↦ (hwn _).trans (le_max_right _ _))
  have hdiff : ∀ τ, ‖f τ - w (b τ)‖ ^ 2 ≤ K * β ^ 2 := fun τ ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun a _ ↦ sq_nonneg _)]
    calc ∑ a, ‖(f τ - w (b τ)) a‖ ^ 2 ≤ ∑ _a : Fin K, β ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have h0 := he0 a τ
          have h1 := heβ a τ
          simp only [he] at h0 h1
          exact pow_le_pow_left₀ h0 h1 2
      _ = K * β ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have I1 : ∫ ω, ‖f (T ω) - w (b (T ω))‖ ^ 2 ∂P ≤ K * β ^ 2 :=
    hint _ _ (fun ω ↦ sq_nonneg _) fun ω ↦ hdiff _
  have I2 : ∫ ω, ‖f (T ω)‖ ^ 2 ∂P ≤ ρ ^ 2 :=
    hint _ _ (fun ω ↦ sq_nonneg _) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hfρ _) 2
  have I3 : ∫ ω, ‖w (b (T ω))‖ ^ 2 ∂P ≤ r ^ 2 :=
    hint _ _ (fun ω ↦ sq_nonneg _) fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (hwn _) 2
  have I0 : 0 ≤ ∫ ω, ‖f (T ω) - w (b (T ω))‖ ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have I0' : 0 ≤ (∫ ω, ‖f (T ω)‖ ^ 2 ∂P) + ∫ ω, ‖w (b (T ω))‖ ^ 2 ∂P :=
    add_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (integral_nonneg fun ω ↦ sq_nonneg _)
  have hΔ : |covarianceHSNorm P (fun ω ↦ f (T ω)) - covarianceHSNorm P (fun ω ↦ w (b (T ω)))| ≤
      β * c := by
    refine hcov.trans ?_
    rw [hc, ← Real.sqrt_sq hβ0.le, ← Real.sqrt_mul (sq_nonneg β)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul I1 (add_le_add I2 I3) I0' (by positivity)
    linarith
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hβc' : β * c ≤ η / 16 := by linarith
  have hcovW : covarianceHSNorm P (fun ω ↦ w (b (T ω))) ≤
      covarianceHSNorm P (fun ω ↦ f (T ω)) + η / 16 := by
    have := (abs_le.1 hΔ).1
    linarith
  have hcovV := covarianceHSNorm_le (P := P) (V := fun ω ↦ f (T ω)) fun ω ↦ hfρ (T ω)
  have hcovW0 : 0 ≤ covarianceHSNorm P (fun ω ↦ w (b (T ω))) := Real.sqrt_nonneg _
  have hθcov : θ * covarianceHSNorm P (fun ω ↦ f (T ω)) ≤ η / 8 := by
    have h1 := mul_le_mul_of_nonneg_left hcovV hθ0.le
    linarith
  have hA : (1 + θ) * (2 * √J * covarianceHSNorm P (fun ω ↦ w (b (T ω))) + η / 8 * √J) ≤
      2 * √J * covarianceHSNorm P (fun ω ↦ f (T ω)) + 3 * η / 4 * √J := by
    have h1 := mul_le_mul_of_nonneg_left hcovW
      (mul_nonneg (mul_nonneg two_pos.le hs0) (by linarith) : (0 : ℝ) ≤ 2 * √J * (1 + θ))
    have h2 := mul_le_mul_of_nonneg_left hθcov (mul_nonneg two_pos.le hs0 : (0 : ℝ) ≤ 2 * √J)
    have h3 := mul_le_mul_of_nonneg_left hθ1 (mul_nonneg hη.le hs0 : (0 : ℝ) ≤ η * √J)
    linarith
  have hB : (K : ℝ) * ((1 + 1 / θ) * (β ^ 2 * (2 ^ 41 * (√J + J)))) ≤ η / 4 * √J := by
    have h1 : 1 + 1 / θ ≤ 2 / θ := by
      rw [le_div_iff₀ hθ0, add_mul, one_div, inv_mul_cancel₀ hθ0.ne']
      linarith
    have h2 : √J + J ≤ 2 * √J := by linarith
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h3 : (K : ℝ) * β * 2 ^ 43 ≤ η * θ / 4 := by linarith
    have hA1 : (1 + 1 / θ) * (β ^ 2 * (2 ^ 41 * (√J + J))) ≤
        (2 / θ) * (β ^ 2 * (2 ^ 41 * (2 * √J))) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num))
        (sq_nonneg β)) (mul_nonneg (sq_nonneg β) (mul_nonneg (by norm_num) (add_nonneg hs0 hJ0)))
        (div_pos two_pos hθ0).le
    have hq : 0 ≤ β / θ * √J := mul_nonneg (div_nonneg hβ0.le hθ0.le) hs0
    calc (K : ℝ) * ((1 + 1 / θ) * (β ^ 2 * (2 ^ 41 * (√J + J)))) ≤
          K * ((2 / θ) * (β ^ 2 * (2 ^ 41 * (2 * √J)))) := mul_le_mul_of_nonneg_left hA1 hK
      _ = (K * β * 2 ^ 43) * (β / θ * √J) := by ring
      _ ≤ (η * θ / 4) * (β / θ * √J) := mul_le_mul_of_nonneg_right h3 hq
      _ = η / 4 * β * √J := by field_simp
      _ ≤ η / 4 * 1 * √J :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ1 (by linarith)) hs0
      _ = η / 4 * √J := by ring
  have hmono : (1 + θ) * varianceCondExp P (fun ω ↦ w (b (T ω))) Y ≤
      (1 + θ) * (2 * √J * covarianceHSNorm P (fun ω ↦ w (b (T ω))) + η / 8 * √J) :=
    mul_le_mul_of_nonneg_left hRW (by linarith)
  linarith

end B0142

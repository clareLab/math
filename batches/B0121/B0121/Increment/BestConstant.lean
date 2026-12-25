module

public import B0121.Increment.Sharp

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

theorem mul_sinPowIntegral_le_angleIntegral (d : ℕ) (hd : 1 ≤ d) (z c : ℝ) :
    c * sinPowIntegral d π ≤ angleIntegral d z c := by
  have hc1 : Continuous fun t ↦ max (z * cos t + c * sin t) 0 * sin t ^ (d - 1) := by fun_prop
  have hc2 : Continuous fun t ↦ z * (sin t ^ (d - 1) * cos t) := by fun_prop
  have hc3 : Continuous fun t ↦ c * sin t ^ d := by fun_prop
  have h1 : ∫ t in (0 : ℝ)..π, (z * (sin t ^ (d - 1) * cos t) + c * sin t ^ d) =
      c * sinPowIntegral d π := by
    rw [intervalIntegral.integral_add (hc2.intervalIntegrable 0 π) (hc3.intervalIntegrable 0 π),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_sin_pow_div d hd t)
        ((by fun_prop : Continuous fun t ↦ sin t ^ (d - 1) * cos t).intervalIntegrable 0 π),
      sin_zero, sin_pi, zero_pow (show d ≠ 0 by omega), zero_div, sub_zero, mul_zero, zero_add]
    rfl
  rw [angleIntegral, ← h1]
  refine intervalIntegral.integral_mono_on pi_pos.le
    ((hc2.add hc3).intervalIntegrable 0 π) (hc1.intervalIntegrable 0 π) fun t ht ↦ ?_
  have hs : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have e : sin t ^ d = sin t ^ (d - 1) * sin t := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hm := le_max_left (z * cos t + c * sin t) 0
  have hp := pow_nonneg hs (d - 1)
  rw [e]
  nlinarith

theorem mul_pow_div_pow_eq (x y B : ℝ) (n : ℕ) (hx : x ^ (n + 1) ≠ 0) (hy : y ^ (n + 1) ≠ 0) :
    x * (x ^ n * B / y ^ (n + 1)) * (y / x) ^ (n + 1) = B := by
  have e : x * (x ^ n * B / y ^ (n + 1)) * (y / x) ^ (n + 1) =
      B * ((x * x ^ n / x ^ (n + 1)) * (y ^ (n + 1) / y ^ (n + 1))) := by
    rw [div_pow]
    ring
  rw [e, ← pow_succ', div_self hx, div_self hy, mul_one, mul_one]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pos_and_le_of_smul_mem {e₁ e : E} (he : ‖e‖ = 1) {ε ρ : ℝ} (hρ : 0 < ρ)
    (hv : ρ • e ∈ truncatedCone e₁ ε 0) :
    0 < ⟪e₁, e⟫ ∧ ‖e - ⟪e₁, e⟫ • e₁‖ ≤ ε * ⟪e₁, e⟫ := by
  obtain ⟨h1, -, h3⟩ := hv
  rw [real_inner_smul_right] at h1 h3
  have e2 : ρ • e - (ρ * ⟪e₁, e⟫) • e₁ = ρ • (e - ⟪e₁, e⟫ • e₁) := by
    rw [smul_sub, smul_smul]
  rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, add_zero] at h3
  have h4 : ‖e - ⟪e₁, e⟫ • e₁‖ ≤ ε * ⟪e₁, e⟫ := by
    have h5 : ρ * ‖e - ⟪e₁, e⟫ • e₁‖ ≤ ρ * (ε * ⟪e₁, e⟫) := by
      rw [show ρ * (ε * ⟪e₁, e⟫) = ε * (ρ * ⟪e₁, e⟫) by ring]
      exact h3
    exact le_of_mul_le_mul_left h5 hρ
  have h6 : 0 ≤ ⟪e₁, e⟫ := by
    by_contra hneg
    rw [not_le] at hneg
    nlinarith
  refine ⟨?_, h4⟩
  rcases h6.eq_or_lt with h0 | h0
  · exfalso
    rw [← h0, zero_smul, sub_zero, mul_zero, he] at h4
    norm_num at h4
  · exact h0

theorem inv_smul_mem_truncatedCone {e₁ e : E} {ε : ℝ} (hpos : 0 < ⟪e₁, e⟫)
    (hw : ‖e - ⟪e₁, e⟫ • e₁‖ ≤ ε * ⟪e₁, e⟫) : ⟪e₁, e⟫⁻¹ • e ∈ truncatedCone e₁ ε 0 := by
  have hi : ⟪e₁, ⟪e₁, e⟫⁻¹ • e⟫ = 1 := by
    rw [real_inner_smul_right, inv_mul_cancel₀ hpos.ne']
  refine ⟨by rw [hi]; norm_num, hi.le, ?_⟩
  rw [hi, add_zero, mul_one, one_smul]
  have e2 : ⟪e₁, e⟫⁻¹ • e - e₁ = ⟪e₁, e⟫⁻¹ • (e - ⟪e₁, e⟫ • e₁) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [e2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
  calc ⟪e₁, e⟫⁻¹ * ‖e - ⟪e₁, e⟫ • e₁‖ ≤ ⟪e₁, e⟫⁻¹ * (ε * ⟪e₁, e⟫) :=
        mul_le_mul_of_nonneg_left hw (inv_nonneg.2 hpos.le)
    _ = ε := by rw [mul_comm ε, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

theorem inv_sqrt_le_inner {e₁ e : E} (he₁ : ‖e₁‖ = 1) (he : ‖e‖ = 1) {ε : ℝ}
    (hpos : 0 < ⟪e₁, e⟫) (hw : ‖e - ⟪e₁, e⟫ • e₁‖ ≤ ε * ⟪e₁, e⟫) :
    1 / √(1 + ε ^ 2) ≤ ⟪e₁, e⟫ := by
  have hn := norm_sq_eq_inner_sq_add he₁ e
  rw [he] at hn
  have hw0 := norm_nonneg (e - ⟪e₁, e⟫ • e₁)
  have h2 : ‖e - ⟪e₁, e⟫ • e₁‖ ^ 2 ≤ (ε * ⟪e₁, e⟫) ^ 2 := pow_le_pow_left₀ hw0 hw 2
  have h3 : 1 ≤ (1 + ε ^ 2) * ⟪e₁, e⟫ ^ 2 := by nlinarith
  have hs : 0 < √(1 + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_iff₀ hs]
  have h4 : √((1 + ε ^ 2) * ⟪e₁, e⟫ ^ 2) = √(1 + ε ^ 2) * ⟪e₁, e⟫ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hpos.le]
  calc (1 : ℝ) = √1 := Real.sqrt_one.symm
    _ ≤ √((1 + ε ^ 2) * ⟪e₁, e⟫ ^ 2) := Real.sqrt_le_sqrt h3
    _ = ⟪e₁, e⟫ * √(1 + ε ^ 2) := by rw [h4, mul_comm]

theorem norm_le_of_mem_polarSet {e₁ : E} (he₁ : ‖e₁‖ = 1) {ε δ : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {x : E}
    (hx : x ∈ polarSet (truncatedCone e₁ ε δ)) :
    ‖x‖ ≤ 4 / (ε * δ) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [norm_zero]
    exact div_nonneg (by norm_num) (mul_pos hε hδ).le
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hc : 0 < ε * δ / (4 * ‖x‖) := div_pos (mul_pos hε hδ) (by linarith)
  have hv : ‖(ε * δ / (4 * ‖x‖)) • x‖ < ε * δ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have e : ε * δ / (4 * ‖x‖) * ‖x‖ = ε * δ / 4 := by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hn.ne']
    rw [e]
    linarith [mul_pos hε hδ]
  have h := hx _ (mem_of_norm_lt he₁ hε hε1 hδ hδ1 hv)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have e : ε * δ / (4 * ‖x‖) * ‖x‖ ^ 2 = ‖x‖ * (ε * δ) / 4 := by
    rw [div_mul_eq_mul_div, sq, ← mul_assoc, mul_div_mul_right _ _ hn.ne']
    ring
  rw [e] at h
  rw [le_div_iff₀ (mul_pos hε hδ)]
  linarith

theorem mem_polarSet_of_norm_lt {e₁ : E} (he₁ : ‖e₁‖ = 1) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) (hδ1 : δ ≤ 1 / 2) {x : E} (hx : ‖x‖ < 1 / 2) :
    x ∈ polarSet (truncatedCone e₁ ε δ) := fun v hv ↦ by
  have h2 := norm_lt_two_of_mem he₁ hε hε1 hδ1 hv
  have h3 := real_inner_le_norm x v
  nlinarith [norm_nonneg x, norm_nonneg v]

theorem span_eq_top_of_ball {K : Set E} {r : ℝ} (hr : 0 < r)
    (h : ∀ x : E, ‖x‖ < r → x ∈ K) : Submodule.span ℝ K = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun w ↦ ?_
  rcases eq_or_ne w 0 with rfl | hw
  · exact Submodule.zero_mem _
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hc : 0 < r / 2 / ‖w‖ := div_pos (half_pos hr) hn
  have hm : (r / 2 / ‖w‖) • w ∈ K := by
    refine h _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_cancel₀ _ hn.ne']
    linarith
  have h2 := Submodule.smul_mem _ (r / 2 / ‖w‖)⁻¹ (Submodule.subset_span (R := ℝ) hm)
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at h2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem volume_truncatedCone_lt_top {e₁ : E} (he₁ : ‖e₁‖ = 1) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 2) (hδ1 : δ ≤ 1 / 2) :
    volume (truncatedCone e₁ ε δ) < ∞ := by
  refine lt_of_le_of_lt (measure_mono fun v hv ↦ ?_)
    (measure_closedBall_lt_top (x := (0 : E)) (r := 2))
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_lt_two_of_mem he₁ hε hε1 hδ1 hv).le

theorem volume_truncatedCone_pos {e₁ : E} (he₁ : ‖e₁‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) : 0 < volume (truncatedCone e₁ ε 0) := by
  refine lt_of_lt_of_le (Metric.measure_ball_pos volume ((1 / 2 : ℝ) • e₁) (by linarith :
    (0 : ℝ) < ε / 8)) (measure_mono fun v hv ↦ ?_)
  rw [Metric.mem_ball, dist_eq_norm] at hv
  exact mem_truncatedCone_zero_of_norm_lt he₁ hε hε1 hv

theorem increment_ge_of_truncatedCone {d : ℕ} (hdE : Module.finrank ℝ E = d) (hd : 1 ≤ d)
    {e₁ : E} (he₁ : ‖e₁‖ = 1) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) :
    IsCompact (polarSet (truncatedCone e₁ ε δ)) ∧ Convex ℝ (polarSet (truncatedCone e₁ ε δ)) ∧
      (∀ v ∈ Submodule.span ℝ (polarSet (truncatedCone e₁ ε δ)), ‖v‖ < 1 / 2 →
        v ∈ polarSet (truncatedCone e₁ ε δ)) ∧
      Submodule.span ℝ (polarSet (truncatedCone e₁ ε δ)) = ⊤ ∧
      0 < bodyIntrinsicVolume (convexHull ℝ (insert ((((d : ℝ) + 1) / d) • e₁)
        (polarSet (truncatedCone e₁ ε δ)))) -
          bodyIntrinsicVolume (polarSet (truncatedCone e₁ ε δ)) ∧
      (1 / √(1 + ε ^ 2)) ^ (d + 1) / (1 + δ) ^ d * (incrementConstant d *
        polarVolume (polarSet (truncatedCone e₁ ε δ)) * ‖(((d : ℝ) + 1) / d) • e₁‖ ^ (d + 1)) ≤
      bodyIntrinsicVolume (convexHull ℝ (insert ((((d : ℝ) + 1) / d) • e₁)
        (polarSet (truncatedCone e₁ ε δ)))) -
          bodyIntrinsicVolume (polarSet (truncatedCone e₁ ε δ)) := by
  set C := truncatedCone e₁ ε δ with hC
  set C₀ := truncatedCone e₁ ε 0 with hC₀
  set K := polarSet C with hK_def
  set p : E := (((d : ℝ) + 1) / d) • e₁ with hp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hR : ∀ x ∈ K, ‖x‖ ≤ 4 / (ε * δ) := fun x hx ↦
    norm_le_of_mem_polarSet he₁ hε hε1 hδ hδ1 hx
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded (isClosed_polarSet C)
    (isBounded_iff_forall_norm_le.2 ⟨_, hR⟩)
  have hballE : ∀ x : E, ‖x‖ < 1 / 2 → x ∈ K := fun x hx ↦
    mem_polarSet_of_norm_lt he₁ hε.le hε1 hδ1 hx
  have hK : K.Nonempty := ⟨0, hballE 0 (by norm_num)⟩
  have hspan : Submodule.span ℝ K = ⊤ := span_eq_top_of_ball (by norm_num) hballE
  set L := Submodule.span ℝ K with hL_def
  have hKL : K ⊆ L := Submodule.subset_span
  set f : L ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofTop E L hspan
  have hmp : MeasurePreserving f := f.measurePreserving
  have hdL : Module.finrank ℝ L = d := f.toLinearEquiv.finrank_eq.trans hdE
  have hd' : 1 ≤ Module.finrank ℝ L := hdL ▸ hd
  set h : L → ℝ := fun v ↦ supportFunction K v with hh_def
  have hh : Continuous h := continuous_supportFunction_span hK hR
  have hhom : ∀ ρ : ℝ, 0 < ρ → ∀ v : L, h (ρ • v) = ρ * h v :=
    fun ρ hρ v ↦ supportFunction_span_smul hK hR ρ hρ v
  have hTS : ∀ (g : E) (t : L), ⟪L.orthogonalProjectionOnto g, t⟫ = ⟪g, L.subtypeₗᵢ t⟫ :=
    fun g t ↦ Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := L) t g
  set T := L.orthogonalProjectionOnto
  set z := ‖p - L.subtypeₗᵢ (T p)‖
  set a : L := T p
  have hz : z ^ 2 + ‖a‖ ^ 2 = ‖p‖ ^ 2 := norm_sq_sub_adjoint_add T L.subtypeₗᵢ hTS p
  have hballL : ∀ v ∈ L, ‖v‖ < 1 / 2 → v ∈ K := fun v _ hv ↦ hballE v hv
  have hq : ∀ e : L, ‖e‖ = 1 → 0 < h e := by
    intro e he
    have := mul_norm_le_supportFunction hR (by norm_num : (0 : ℝ) < 1 / 2) hballL e.2
    have hn : ‖(e : E)‖ = 1 := he
    rw [hn] at this
    exact lt_of_lt_of_le (by norm_num) this
  have hup := lintegral_incrementDensity_le_volume hd' (norm_nonneg _) a hh hhom hq
    (norm_nonneg p) (by linarith [hz] : z ^ 2 + ‖a‖ ^ 2 ≤ ‖p‖ ^ 2)
  have hfinP := volume_polar_ne_top hR (by norm_num : (0 : ℝ) < 1 / 2) hballL
  have hfin : ∫⁻ u, incrementDensity z a h u ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) hfinP) hup
  have hC0m : MeasurableSet C₀ := (isClosed_truncatedCone e₁ ε 0).measurableSet
  have hCm : MeasurableSet C := (isClosed_truncatedCone e₁ ε δ).measurableSet
  have hC0fin := volume_truncatedCone_lt_top he₁ hε.le hε1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hCfin := volume_truncatedCone_lt_top he₁ hε.le hε1 hδ1
  have hC0pos := volume_truncatedCone_pos he₁ hε hε1
  set g : L → ℝ≥0∞ := (f ⁻¹' C₀).indicator 1 with hg_def
  have hgm : Measurable g := measurable_one.indicator (hmp.measurable hC0m)
  have hgint : ∫⁻ u, g u = volume C₀ := by
    rw [hg_def, lintegral_indicator_one (hmp.measurable hC0m),
      hmp.measure_preimage hC0m.nullMeasurableSet]
  set B := sinPowIntegral d π with hB_def
  have hB : 0 < B := sinPowIntegral_pos d pi_pos le_rfl
  set s : ℝ := 1 / √(1 + ε ^ 2) with hs_def
  have hs0 : 0 < s := by rw [hs_def]; positivity
  set κ : ℝ := B * s ^ (d + 1) with hκ_def
  have hκ : 0 ≤ κ := mul_nonneg hB.le (pow_nonneg hs0.le _)
  have hpn : ‖p‖ = ((d : ℝ) + 1) / d := by
    rw [hp, norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_of_pos (div_pos (by positivity) hd0)]
  have hδd : 0 < (1 + δ) ^ d := pow_pos (by linarith) d
  have hb : ∀ e : L, ‖e‖ = 1 → ENNReal.ofReal κ * rayIntegral g e ≤
      ENNReal.ofReal (angleIntegral (Module.finrank ℝ L) z (⟪a, e⟫ - h e)) := by
    intro e he
    have he' : ‖(e : E)‖ = 1 := he
    by_cases hΩ : 0 < ⟪e₁, (e : E)⟫ ∧ ‖(e : E) - ⟪e₁, (e : E)⟫ • e₁‖ ≤ ε * ⟪e₁, (e : E)⟫
    · obtain ⟨hpos, hw⟩ := hΩ
      set et := ⟪e₁, (e : E)⟫ with het
      set l : L → ℝ := fun v ↦ ⟪e₁, (v : E)⟫ with hl_def
      have hlhom : ∀ ρ : ℝ, 0 < ρ → ∀ v : L, l (ρ • v) = ρ * l v := by
        intro ρ _ v
        simp only [hl_def, Submodule.coe_smul, real_inner_smul_right]
      have hsub : f ⁻¹' C₀ ⊆ {v : L | l v ≤ 1} := fun v hv ↦ hv.2.1
      have hray : rayIntegral g e ≤ rayIntegral ({v : L | l v ≤ 1}.indicator 1) e := by
        unfold rayIntegral
        exact lintegral_mono fun ρ ↦ mul_le_mul' le_rfl
          (Set.indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le) _)
      rw [rayIntegral_indicator_le_one hd' hlhom (show 0 < l e from hpos), hdL] at hray
      refine (mul_le_mul' le_rfl hray).trans ?_
      rw [← ENNReal.ofReal_mul hκ, hdL]
      apply ENNReal.ofReal_le_ofReal
      have hangle := mul_sinPowIntegral_le_angleIntegral d hd z (⟪a, e⟫ - h e)
      have hae : ⟪a, e⟫ = ((d : ℝ) + 1) / d * et := by
        have h1 : ⟪a, e⟫ = ⟪p, (e : E)⟫ := hTS p e
        rw [h1, hp, real_inner_smul_left, het]
      have hhe : h e ≤ et := by
        refine supportFunction_le hK fun x hx ↦ ?_
        have hm := truncatedCone_mono (δ := δ) hε.le hδ.le (inv_smul_mem_truncatedCone hpos hw)
        have h1 := hx _ hm
        rw [real_inner_smul_right, inv_mul_le_iff₀ hpos, mul_one] at h1
        exact h1
      have hc' : et / d ≤ ⟪a, e⟫ - h e := by
        rw [hae]
        have e2 : ((d : ℝ) + 1) / d * et - et = et / d := by
          rw [add_div, div_self hd0.ne']
          ring
        linarith
      have hset : s ≤ et := inv_sqrt_le_inner he₁ he' hpos hw
      have h1 : s ^ (d + 1) ≤ et ^ (d + 1) := pow_le_pow_left₀ hs0.le hset _
      have h2 : et ^ (d + 1) * (1 / et) ^ d = et := by
        rw [one_div, inv_pow, pow_succ, mul_comm (et ^ d) et, mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero d hpos.ne'), mul_one]
      have h3 : s ^ (d + 1) * (1 / et) ^ d ≤ et :=
        (mul_le_mul_of_nonneg_right h1 (pow_nonneg (one_div_pos.2 hpos).le d)).trans_eq h2
      calc κ * ((1 / et) ^ d / d) = B * (s ^ (d + 1) * (1 / et) ^ d) / d := by
            rw [hκ_def]
            ring
        _ ≤ B * et / d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hB.le) hd0.le
        _ = et / d * B := by ring
        _ ≤ (⟪a, e⟫ - h e) * B := mul_le_mul_of_nonneg_right hc' hB.le
        _ ≤ _ := hangle
    · have h0 : rayIntegral g e = 0 := by
        rw [rayIntegral]
        refine (setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_).trans lintegral_zero
        have hρ' : (0 : ℝ) < ρ := hρ
        have hn : ρ • e ∉ f ⁻¹' C₀ := by
          intro hm
          have hm' : ρ • (e : E) ∈ C₀ := by
            have : f (ρ • e) = ρ • (e : E) := rfl
            rw [mem_preimage, this] at hm
            exact hm
          exact hΩ (pos_and_le_of_smul_mem he' hρ' hm')
        rw [hg_def, indicator_of_notMem hn, mul_zero]
      rw [h0, mul_zero]
      exact zero_le
  have hge := le_lintegral_incrementDensity hd' z a hh hhom hgm κ hb
  rw [hgint, hdL] at hge
  have hdir : 0 < directionConstant d := mul_pos (by positivity) (radialGammaIntegral_pos d)
  have hlow := ENNReal.toReal_mono hfin hge
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hdir.le,
    ENNReal.toReal_ofReal hκ] at hlow
  have hV0 : 0 < (volume C₀).toReal := ENNReal.toReal_pos hC0pos.ne' hC0fin.ne
  have hI : bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K =
      √(2 * π) * (∫⁻ u, incrementDensity z a h u).toReal := increment_eq_lintegral L hK hR hKL p
  have hP : polarVolume K ≤ (1 + δ) ^ d * (volume C₀).toReal := by
    have hsub : {v : L | ∀ x ∈ K, ⟪x, (v : E)⟫ ≤ 1} ⊆ f ⁻¹' C := fun v hv ↦
      mem_truncatedCone_of_polar he₁ hε hδ hv
    have h1 : volume {v : L | ∀ x ∈ K, ⟪x, (v : E)⟫ ≤ 1} ≤ volume C :=
      (measure_mono hsub).trans_eq (hmp.measure_preimage hCm.nullMeasurableSet)
    have h2 := ENNReal.toReal_mono hCfin.ne h1
    rw [volume_truncatedCone he₁ hδ.le, hdE, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hδd.le] at h2
    exact h2
  have hCN : incrementConstant d * ‖p‖ ^ (d + 1) = √(2 * π) * directionConstant d * B := by
    have hd1 : ((d : ℝ) + 1) ^ (d + 1) ≠ 0 := pow_ne_zero _ (by positivity)
    have hdd : (d : ℝ) ^ (d + 1) ≠ 0 := pow_ne_zero _ hd0.ne'
    calc incrementConstant d * ‖p‖ ^ (d + 1) = √(2 * π) * directionConstant d *
          (d * ((d : ℝ) ^ d * B / ((d : ℝ) + 1) ^ (d + 1))) * (((d : ℝ) + 1) / d) ^ (d + 1) := by
          rw [← increment_constant_eq d, hpn, hB_def]
      _ = _ := by
          rw [mul_assoc (√(2 * π) * directionConstant d),
            mul_pow_div_pow_eq (d : ℝ) ((d : ℝ) + 1) B d hdd hd1]
  have hpos : 0 < √(2 * π) * (directionConstant d * κ * (volume C₀).toReal) := by
    exact mul_pos (Real.sqrt_pos.2 (by positivity))
      (mul_pos (mul_pos hdir (mul_pos hB (pow_pos hs0 _))) hV0)
  have hIlow : √(2 * π) * (directionConstant d * κ * (volume C₀).toReal) ≤
      bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K := by
    rw [hI]
    exact mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg _)
  refine ⟨hKc, convex_polarSet C, fun v _ hv ↦ hballE v hv, hspan, hpos.trans_le hIlow, ?_⟩
  have hA : 0 ≤ s ^ (d + 1) / (1 + δ) ^ d * (√(2 * π) * directionConstant d * B) :=
    mul_nonneg (div_nonneg (pow_nonneg hs0.le _) hδd.le)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hdir.le) hB.le)
  calc s ^ (d + 1) / (1 + δ) ^ d * (incrementConstant d * polarVolume K * ‖p‖ ^ (d + 1)) =
        s ^ (d + 1) / (1 + δ) ^ d * (√(2 * π) * directionConstant d * B) * polarVolume K := by
        rw [← hCN]
        ring
    _ ≤ s ^ (d + 1) / (1 + δ) ^ d * (√(2 * π) * directionConstant d * B) *
        ((1 + δ) ^ d * (volume C₀).toReal) := mul_le_mul_of_nonneg_left hP hA
    _ = √(2 * π) * (directionConstant d * κ * (volume C₀).toReal) *
        ((1 + δ) ^ d / (1 + δ) ^ d) := by
        rw [hκ_def]
        ring
    _ = √(2 * π) * (directionConstant d * κ * (volume C₀).toReal) := by
        rw [div_self hδd.ne', mul_one]
    _ ≤ _ := hIlow

theorem exists_increment_gt {d : ℕ} (hdE : Module.finrank ℝ E = d) (hd : 1 ≤ d) {e₁ : E}
    (he₁ : ‖e₁‖ = 1) {c : ℝ} (hc : c < incrementConstant d) :
    ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧
      (∃ r > 0, ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) ∧ Submodule.span ℝ K = ⊤ ∧
      ∃ p : E, c * polarVolume K * ‖p‖ ^ (d + 1) <
        bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K := by
  set φ : ℝ → ℝ := fun τ ↦ (1 / √(1 + τ ^ 2)) ^ (d + 1) / (1 + τ) ^ d with hφ
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 / 2 → (c ≤ 0 ∨ c < φ τ * incrementConstant d) →
      ∃ K : Set E, IsCompact K ∧ Convex ℝ K ∧
        (∃ r > 0, ∀ v ∈ Submodule.span ℝ K, ‖v‖ < r → v ∈ K) ∧ Submodule.span ℝ K = ⊤ ∧
        ∃ p : E, c * polarVolume K * ‖p‖ ^ (d + 1) <
          bodyIntrinsicVolume (convexHull ℝ (insert p K)) - bodyIntrinsicVolume K := by
    intro τ hτ hτ1 hcτ
    obtain ⟨hKc, hKv, hKb, hKs, hIpos, hIge⟩ :=
      increment_ge_of_truncatedCone hdE hd he₁ hτ hτ1 hτ hτ1
    refine ⟨_, hKc, hKv, ⟨1 / 2, by norm_num, hKb⟩, hKs, (((d : ℝ) + 1) / d) • e₁, ?_⟩
    set P := polarVolume (polarSet (truncatedCone e₁ τ τ))
    set N := ‖(((d : ℝ) + 1) / d) • e₁‖ ^ (d + 1)
    have hP0 : 0 ≤ P := ENNReal.toReal_nonneg
    have hN0 : 0 ≤ N := pow_nonneg (norm_nonneg _) _
    rcases hcτ with hc0 | hcφ
    · have : c * P * N ≤ 0 := by nlinarith [mul_nonneg hP0 hN0]
      linarith
    · rcases (mul_nonneg hP0 hN0).eq_or_lt with h0 | h0
      · have : c * P * N = 0 := by
          rw [mul_assoc, ← h0, mul_zero]
        linarith
      · calc c * P * N = c * (P * N) := by ring
          _ < φ τ * incrementConstant d * (P * N) := mul_lt_mul_of_pos_right hcφ h0
          _ = φ τ * (incrementConstant d * P * N) := by ring
          _ ≤ _ := hIge
  rcases le_or_gt c 0 with hc0 | hc0
  · exact key (1 / 2) (by norm_num) le_rfl (Or.inl hc0)
  have hC : 0 < incrementConstant d := hc0.trans hc
  have hq1 : c / incrementConstant d < 1 := (div_lt_one hC).2 hc
  have h1 : Continuous fun τ : ℝ ↦ (1 / √(1 + τ ^ 2)) ^ (d + 1) :=
    (continuous_const.div (Real.continuous_sqrt.comp (by fun_prop))
      fun τ ↦ (Real.sqrt_pos.2 (by positivity)).ne').pow _
  have hφc : ContinuousAt φ 0 := by
    rw [hφ]
    exact h1.continuousAt.div₀ (by fun_prop) (by simp)
  have hφ0 : φ 0 = 1 := by simp [hφ]
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 1) := by
    rw [← hφ0]
    exact hφc.tendsto.mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), c / incrementConstant d < φ τ :=
    hlim.eventually (lt_mem_nhds hq1)
  have hev2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  have hev3 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  obtain ⟨τ, hτq, hτ1, hτ0⟩ := (hev1.and (hev2.and hev3)).exists
  exact key τ hτ0 hτ1.le (Or.inr ((div_lt_iff₀ hC).1 hτq))

end B0121

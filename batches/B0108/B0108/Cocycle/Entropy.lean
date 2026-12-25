module

public import B0108.Cocycle.Induced
public import B0108.Cocycle.Orbit
public import B0108.Cocycle.UniformConstant
public import B0108.Info.Countable
public import B0039.Main
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Filter

namespace B0108

open B0039

noncomputable section

theorem lawEntropy_eq_zero_of_ae_eq {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → Λ}
    (_hU : Measurable U) {u₀ : Λ} (h : ∀ᵐ x ∂μ, U x = u₀) : lawEntropy μ U = 0 := by
  have h1 : μ (U ⁻¹' {u₀}) = 1 := by
    rw [measure_congr (ae_eq_univ.2 (ae_iff.1 h)), measure_univ]
  refine tsum_eq_zero_iff.2 fun u => ?_
  by_cases hu : u = u₀
  · rw [hu, h1, ENNReal.toReal_one, Real.negMulLog_one, zero_div, ENNReal.ofReal_zero]
  · have h2 : μ (U ⁻¹' {u}) = 0 := measure_mono_null (fun x hx => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      show ¬ U x = u₀
      rw [hx]
      exact hu) (ae_iff.1 h)
    rw [h2, ENNReal.toReal_zero, Real.negMulLog_zero, zero_div, ENNReal.ofReal_zero]

theorem sq_dist_isometry_mul_le {Λ X : Type*} [Group Λ] [MetricSpace X] (ρ : Λ →* (X ≃ᵢ X))
    (o : X) (u v : Λ) :
    dist o (ρ (u * v) o) ^ 2 ≤ 2 * dist o (ρ u o) ^ 2 + 2 * dist o (ρ v o) ^ 2 := by
  have h := sq_dist_le o (ρ u o) (ρ (u * v) o)
  rw [map_mul, IsometryEquiv.mul_apply, (ρ u).dist_eq] at h
  rw [map_mul, IsometryEquiv.mul_apply]
  exact h

theorem dist_isometry_inv {Λ X : Type*} [Group Λ] [MetricSpace X] (ρ : Λ →* (X ≃ᵢ X)) (o : X)
    (u : Λ) : dist o (ρ u⁻¹ o) = dist o (ρ u o) := by
  have e : ρ u (ρ u⁻¹ o) = o := by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one,
      id_eq]
  rw [← (ρ u).dist_eq o (ρ u⁻¹ o), e, dist_comm]

theorem cocycleEntropyBound : Statements.CocycleEntropyBound := by
  intro hH
  obtain ⟨K, hK, hthmA⟩ := sofic_gaussian_action hH
  refine ⟨K, hK, fun Γ _ S hS hFP => ?_⟩
  obtain ⟨A, hA0, hAfix⟩ := exists_uniformFixedPointConstant S hS hFP
  refine ⟨A, hA0, fun Λ Ω _ _ _ _ _ μ _ _ _ _ α hsof hα hc HS hHS0 hHS => ?_⟩
  set Θ : ℝ := 3 + Real.logb 2 S.card + HS with hΘ
  set B : ℝ := K * (1 + 4 * A ^ 2 * Θ) with hB
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · have htriv : ∀ g : Γ, g = 1 := by
      intro g
      have hg : g ∈ Subgroup.closure (S : Set Γ) := by
        rw [hS]
        exact Subgroup.mem_top g
      rw [hS0, Finset.coe_empty, Subgroup.closure_empty] at hg
      exact Subgroup.mem_bot.1 hg
    have hα1 : ∀ g, ∀ᵐ x ∂μ, α g x = 1 := fun g => by
      rw [htriv g]
      exact cocycle_one_ae hc
    have hB0 : 0 ≤ B := by
      rw [hB, hΘ, hS0, Finset.card_empty, Nat.cast_zero, Real.logb_zero]
      have h1 : 0 ≤ 4 * A ^ 2 * (3 + 0 + HS) := mul_nonneg (by positivity) (by linarith)
      exact mul_nonneg (by linarith) (by linarith)
    refine ⟨fun g => by rw [lawEntropy_eq_zero_of_ae_eq (hα g) (hα1 g)]; exact zero_le,
      fun _ => ⟨fun _ => 1, ⊥, measurable_const, ?_, fun g => ?_, ?_, ?_⟩⟩
    · rw [Subgroup.coe_bot]
      exact Set.finite_singleton 1
    · filter_upwards [hα1 g] with x hx
      rw [hx, inv_one, mul_one, mul_one]
      exact Subgroup.one_mem _
    · rw [lawEntropy_eq_zero_of_ae_eq measurable_const (Eventually.of_forall fun _ => rfl)]
      exact zero_le
    · rw [Subgroup.card_bot, Nat.cast_one, Real.logb_one]
      exact hB0
  classical
  have hk1 : (1 : ℝ) ≤ S.card := by exact_mod_cast hSne.card_pos
  have hk : (0 : ℝ) < S.card := by linarith
  have hlogk : 0 ≤ Real.logb 2 S.card := Real.logb_nonneg one_lt_two hk1
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; linarith
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat Λ
  let p : Γ → Λ → ℝ := fun s u => (μ (α s ⁻¹' {u})).toReal
  have hp0 : ∀ s u, 0 ≤ p s u := fun s u => ENNReal.toReal_nonneg
  have hp1 : ∀ s u, p s u ≤ 1 := fun s u => law_le_one (α s) u
  have hpsum : ∀ s, HasSum (p s) 1 := fun s =>
    (summable_law (hα s)).hasSum_iff.2 (tsum_law (hα s))
  let q : Λ → ℝ := fun u => (∑ s ∈ S, p s u) / S.card
  have hq0 : ∀ u, 0 ≤ q u := fun u => div_nonneg (Finset.sum_nonneg fun s _ => hp0 s u) hk.le
  have hq1 : ∀ u, q u ≤ 1 := fun u => by
    rw [div_le_one hk]
    calc ∑ s ∈ S, p s u ≤ ∑ s ∈ S, (1 : ℝ) := Finset.sum_le_sum fun s _ => hp1 s u
      _ = S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hqsum : HasSum q 1 := by
    have h1 := (hasSum_sum fun s (_ : s ∈ S) => hpsum s).div_const (S.card : ℝ)
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hk.ne'] at h1
  let q₀ : Λ → ℝ := fun u => 1 / 2 / 2 ^ enc u
  have hq₀0 : ∀ u, 0 < q₀ u := fun u => by positivity
  have hq₀1 : ∀ u, q₀ u ≤ 1 := fun u => by
    have h2 : (1 : ℝ) ≤ 2 ^ enc u := one_le_pow₀ one_le_two
    show 1 / 2 / 2 ^ enc u ≤ 1
    rw [div_le_one (by positivity)]
    linarith
  have hq₀s : Summable q₀ := (summable_geometric_two' 1).comp_injective henc
  have hq₀le : ∑' u, q₀ u ≤ 1 := by
    have h1 := hq₀s.tsum_le_tsum_of_inj enc henc
      (fun _ _ => by positivity) (fun _ => le_rfl) (summable_geometric_two' 1)
    rwa [tsum_geometric_two'] at h1
  let lam : Λ → ℝ := fun u => (q u + q₀ u) / 2
  have hlam0 : ∀ u, 0 < lam u := fun u => by
    have := hq0 u
    have := hq₀0 u
    show 0 < (q u + q₀ u) / 2
    positivity
  have hlam1 : ∀ u, lam u ≤ 1 := fun u => by
    have := hq1 u
    have := hq₀1 u
    show (q u + q₀ u) / 2 ≤ 1
    linarith
  let c : Λ → ℝ := fun u => 2 - Real.logb 2 (lam u)
  have hc1 : ∀ u, 1 ≤ c u := fun u => by
    have := Real.logb_nonpos one_lt_two (hlam0 u).le (hlam1 u)
    show 1 ≤ 2 - Real.logb 2 (lam u)
    linarith
  have hc2 : ∀ u, (2 : ℝ) ^ (1 - c u) = lam u / 2 := fun u => by
    show (2 : ℝ) ^ (1 - (2 - Real.logb 2 (lam u))) = lam u / 2
    rw [show 1 - (2 - Real.logb 2 (lam u)) = Real.logb 2 (lam u) - 1 by ring,
      Real.rpow_sub two_pos, Real.rpow_logb two_pos (by norm_num) (hlam0 u), Real.rpow_one]
  have hlamsum : Summable fun u => lam u / 2 :=
    ((hqsum.summable.add hq₀s).div_const 2).div_const 2
  have hcs : Summable fun u => (2 : ℝ) ^ (1 - c u) := by
    simp only [hc2]
    exact hlamsum
  have hcle : ∑' u, (2 : ℝ) ^ (1 - c u) ≤ 1 / 2 := by
    simp only [hc2]
    show ∑' u, (q u + q₀ u) / 2 / 2 ≤ 1 / 2
    rw [tsum_div_const, tsum_div_const, hqsum.summable.tsum_add hq₀s, hqsum.tsum_eq]
    linarith
  have hgenΛ : Subgroup.closure (Set.range fun u : Λ => u) = ⊤ := by
    rw [Set.range_id', Subgroup.closure_univ]
  obtain ⟨X, hXsep, ρ, o, hco, hKs, hKb⟩ := hthmA Λ hsof Λ (fun u => u) c hgenΛ hc1 hcs hcle
  let ℓ : Λ → ℝ := fun u => dist o (ρ u o) ^ 2
  have hℓ0 : ∀ u, 0 ≤ ℓ u := fun u => sq_nonneg _
  have hKpos : 0 ≤ K := by linarith
  have hmom : ∀ s ∈ S, ∫⁻ x, ENNReal.ofReal (ℓ (α s x)) ∂μ ≤
      ENNReal.ofReal (2 + Real.logb 2 (2 * S.card)) + lawEntropy μ (α s) := by
    intro s hs
    have hpq : ∀ u, (μ (α s ⁻¹' {u})).toReal ≤ (2 * S.card) * lam u := fun u => by
      have h1 : p s u ≤ ∑ s' ∈ S, p s' u :=
        Finset.single_le_sum (f := fun s' => p s' u) (fun s' _ => hp0 s' u) hs
      have h2 : ∑ s' ∈ S, p s' u = S.card * q u := by
        show _ = (S.card : ℝ) * ((∑ s' ∈ S, p s' u) / S.card)
        field_simp
      have := hq₀0 u
      show p s u ≤ 2 * S.card * ((q u + q₀ u) / 2)
      nlinarith
    have hlog := lintegral_neg_logb_le (hα s) lam hlam0 (by positivity) hpq
    calc ∫⁻ x, ENNReal.ofReal (ℓ (α s x)) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal 2 + ENNReal.ofReal (-Real.logb 2 (lam (α s x)))) ∂μ := by
          refine lintegral_mono fun x => ?_
          refine (ENNReal.ofReal_le_ofReal ((hco (α s x)).trans (le_of_eq ?_))).trans
            ENNReal.ofReal_add_le
          show 2 - Real.logb 2 (lam (α s x)) = 2 + -Real.logb 2 (lam (α s x))
          ring
      _ = ENNReal.ofReal 2 + ∫⁻ x, ENNReal.ofReal (-Real.logb 2 (lam (α s x))) ∂μ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal 2 + (ENNReal.ofReal (Real.logb 2 (2 * S.card)) + lawEntropy μ (α s)) :=
          add_le_add le_rfl hlog
      _ = _ := by
          rw [← add_assoc, ← ENNReal.ofReal_add (by norm_num)
            (Real.logb_nonneg one_lt_two (by linarith))]
  have hmomsum : ∑ s ∈ S, ∫⁻ x, ENNReal.ofReal (ℓ (α s x)) ∂μ ≤
      ENNReal.ofReal (S.card * Θ) := by
    refine (Finset.sum_le_sum hmom).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add le_rfl hHS).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add
        (mul_nonneg (Nat.cast_nonneg _) (by
          rw [Real.logb_mul two_ne_zero hk.ne', Real.logb_self_eq_one one_lt_two]
          linarith)) (mul_nonneg hHS0 (Nat.cast_nonneg _))]
    congr 1
    rw [hΘ, Real.logb_mul two_ne_zero hk.ne', Real.logb_self_eq_one one_lt_two]
    ring
  have hfin : ∀ s ∈ S, ∫⁻ x, ENNReal.ofReal (ℓ (α s x)) ∂μ ≠ ⊤ := fun s hs =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((Finset.single_le_sum (f := fun s => ∫⁻ x, ENNReal.ofReal (ℓ (α s x)) ∂μ)
        (fun _ _ => zero_le) hs).trans hmomsum)
  have hℓm : ∀ U : Ω → Λ, Measurable U → AEStronglyMeasurable (fun x => ℓ (U x)) μ :=
    fun U hU => ((Measurable.of_discrete (f := ℓ)).comp hU).aestronglyMeasurable
  have hintS : ∀ s ∈ (S : Set Γ), Integrable (fun x => ℓ (α s x)) μ := by
    intro s hs
    refine ⟨hℓm _ (hα s), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => hℓ0 _)]
    exact lt_top_iff_ne_top.2 (hfin s hs)
  have hint : ∀ g, Integrable (fun x => dist o (ρ (α g x) o) ^ 2) μ :=
    integrable_cocycle_of_closure hα hc hℓ0 (fun u => by
      show dist o (ρ u⁻¹ o) ^ 2 = dist o (ρ u o) ^ 2
      rw [dist_isometry_inv]) (sq_dist_isometry_mul_le ρ o) hS hintS
  have hintsum : ∑ s ∈ S, ∫ x, ℓ (α s x) ∂μ ≤ S.card * Θ := by
    have e : ∀ s ∈ S, ∫ x, ℓ (α s x) ∂μ = (∫⁻ x, ENNReal.ofReal (ℓ (α s x)) ∂μ).toReal :=
      fun s _ => integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => hℓ0 _)
        (hℓm _ (hα s))
    rw [Finset.sum_congr rfl e, ← ENNReal.toReal_sum hfin]
    exact (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.2 hfin) ENNReal.ofReal_ne_top).2
      hmomsum |>.trans (le_of_eq (ENNReal.toReal_ofReal (mul_nonneg hk.le hΘ0)))
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let Φ := L2Map.inducedHom (μ := μ) (o := o) ρ hα hint hc
  obtain ⟨P, hPfix, hPle⟩ := hAfix (l2Space μ X o) Φ (SeparationQuotient.mk (L2Map.const o))
  obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk P
  have hfix : ∀ g, Φ g (SeparationQuotient.mk f) = SeparationQuotient.mk f := hPfix
  have hequiv : ∀ g, ∀ᵐ x ∂μ, f.toFun (g • x) = ρ (α g x) (f.toFun x) :=
    L2Map.ae_equivariant_of_fixed ρ hα hint hc f hfix
  let F : Ω → ℝ := fun x => dist o (f.toFun x) ^ 2
  have hFi : Integrable F μ := f.integrable.congr (Eventually.of_forall fun x => by
    show dist (f.toFun x) o ^ 2 = dist o (f.toFun x) ^ 2
    rw [dist_comm])
  have hF0 : ∀ x, 0 ≤ F x := fun x => sq_nonneg _
  have hIle : ∫ x, F x ∂μ ≤ A ^ 2 * Θ := by
    have h1 : (S.card : ℝ) * dist (L2Map.const (μ := μ) o) f ^ 2 ≤
        A ^ 2 * ∑ s ∈ S, ∫ x, ℓ (α s x) ∂μ := by
      have e : ∀ s ∈ S, dist (SeparationQuotient.mk (L2Map.const (μ := μ) o))
          (Φ s (SeparationQuotient.mk (L2Map.const o))) ^ 2 = ∫ x, ℓ (α s x) ∂μ := by
        intro s _
        rw [L2Map.inducedHom_mk, SeparationQuotient.dist_mk, L2Map.dist_const_actMap_sq]
      rw [← Finset.sum_congr rfl e, ← SeparationQuotient.dist_mk]
      exact hPle
    have h2 : dist (L2Map.const (μ := μ) o) f ^ 2 = ∫ x, F x ∂μ := by
      rw [L2Map.dist_sq]
      rfl
    rw [h2] at h1
    have h3 := h1.trans (mul_le_mul_of_nonneg_left hintsum (sq_nonneg A))
    have h4 : (S.card : ℝ) * ∫ x, F x ∂μ ≤ S.card * (A ^ 2 * Θ) := by linarith
    exact le_of_mul_le_mul_left h4 hk
  have hFg : ∀ g : Γ, Integrable (fun x => F (g • x)) μ := fun g =>
    (measurePreserving_smul g μ).integrable_comp_of_integrable hFi
  have hFgint : ∀ g : Γ, ∫ x, F (g • x) ∂μ = ∫ x, F x ∂μ := fun g =>
    (measurePreserving_smul g μ).integral_comp (measurableEmbedding_const_smul g) F
  have hent : ∀ U : Ω → Λ, Measurable U → Integrable (fun x => ℓ (U x)) μ →
      ∫ x, ℓ (U x) ∂μ ≤ 4 * A ^ 2 * Θ → lawEntropy μ U ≤ ENNReal.ofReal B := by
    intro U hU hUi hUle
    refine (lawEntropy_le_of_gaussian hU ℓ hℓ0 hKpos hKs hKb).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hUi (Eventually.of_forall fun x => hℓ0 _),
      ← ENNReal.ofReal_mul hKpos, ← ENNReal.ofReal_add hKpos
        (mul_nonneg hKpos (integral_nonneg fun x => hℓ0 _)), hB]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith
  refine ⟨fun g => hent (α g) (hα g) (hint g) ?_, fun hErg => ?_⟩
  · have hle : ∀ᵐ x ∂μ, ℓ (α g x) ≤ 2 * F (g • x) + 2 * F x := by
      filter_upwards [hequiv g] with x hx
      have h1 := sq_dist_le o (f.toFun (g • x)) (ρ (α g x) o)
      have h2 : dist (f.toFun (g • x)) (ρ (α g x) o) = dist o (f.toFun x) := by
        rw [hx, (ρ (α g x)).dist_eq, dist_comm]
      rw [h2] at h1
      exact h1
    calc ∫ x, ℓ (α g x) ∂μ ≤ ∫ x, (2 * F (g • x) + 2 * F x) ∂μ :=
          integral_mono_ae (hint g) (((hFg g).const_mul 2).add (hFi.const_mul 2)) hle
      _ = 4 * ∫ x, F x ∂μ := by
          rw [integral_add ((hFg g).const_mul 2) (hFi.const_mul 2), integral_const_mul,
            integral_const_mul, hFgint]
          ring
      _ ≤ 4 * A ^ 2 * Θ := by linarith
  · have : Nonempty X := ⟨o⟩
    have hprop : MetricallyProper ρ := metricallyProper_of_gaussian ρ o hKpos hKs hKb
    obtain ⟨E, -, hEae, hE⟩ := exists_transfer_of_equivariant ρ hprop α f.measurable hequiv
    obtain ⟨x₀, hx₀, hFx₀⟩ := exists_notMem_null_le_integral hFi (ae_iff.1 hEae)
    have hx₀E : x₀ ∈ E := not_not.1 hx₀
    obtain ⟨h, hhm, hhE, hhL⟩ := hE x₀ hx₀E
    have hFx₀' : F x₀ ≤ A ^ 2 * Θ := hFx₀.trans hIle
    refine ⟨h, stabilizer ρ (f.toFun x₀), hhm, finite_stabilizer ρ hprop _, hhL, ?_, ?_⟩
    · have hle : ∀ᵐ x ∂μ, ℓ (h x) ≤ 2 * F x + 2 * F x₀ := by
        filter_upwards [hEae] with x hx
        have h1 := sq_dist_le o (ρ (h x) (f.toFun x₀)) (ρ (h x) o)
        rw [(ρ (h x)).dist_eq, dist_comm (f.toFun x₀) o, hhE x hx] at h1
        exact h1
      have hb : Integrable (fun x => 2 * F x + 2 * F x₀) μ :=
        (hFi.const_mul 2).add (integrable_const _)
      have hhi : Integrable (fun x => ℓ (h x)) μ :=
        Integrable.mono' hb (hℓm h hhm) (hle.mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hℓ0 _)]
          exact hx)
      refine hent h hhm hhi ?_
      calc ∫ x, ℓ (h x) ∂μ ≤ ∫ x, (2 * F x + 2 * F x₀) ∂μ := integral_mono_ae hhi hb hle
        _ = 2 * ∫ x, F x ∂μ + 2 * F x₀ := by
          rw [integral_add (hFi.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
        _ ≤ 4 * A ^ 2 * Θ := by linarith
    · have hcard := logb_card_le_of_gaussian ℓ hKpos hKs hKb (stabilizer ρ (f.toFun x₀))
        (finite_stabilizer ρ hprop _) (c := 4 * A ^ 2 * Θ) fun u hu => by
          have h1 := sq_dist_le o (f.toFun x₀) (ρ u o)
          have hu' : ρ u (f.toFun x₀) = f.toFun x₀ := (mem_stabilizer ρ).1 hu
          rw [← hu', (ρ u).dist_eq, hu', dist_comm (f.toFun x₀) o] at h1
          show dist o (ρ u o) ^ 2 ≤ 4 * A ^ 2 * Θ
          have : dist o (f.toFun x₀) ^ 2 ≤ A ^ 2 * Θ := hFx₀'
          linarith
      rw [hB]
      linarith

end

end B0108

module

public import B0108.Cocycle.Induced
public import B0108.Cocycle.Orbit
public import B0108.Cocycle.UniformConstant
public import B0108.Cone.Hadamard
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open MeasureTheory Filter Topology

namespace B0108

open B0039

noncomputable section

theorem tendsto_integral_min_mul {Ω Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [DiscreteMeasurableSpace Λ] {μ : Measure Ω} [IsFiniteMeasure μ] {U : Ω → Λ}
    (hU : Measurable U) (ℓ : Λ → ℝ) (hℓ : ∀ u, 0 ≤ ℓ u) :
    Tendsto (fun n : ℕ => ∫ x, min 4 ((1 / ((n : ℝ) + 1)) ^ 2 * ℓ (U x)) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
    (F := fun (n : ℕ) x => min 4 ((1 / ((n : ℝ) + 1)) ^ 2 * ℓ (U x))) (fun _ => (4 : ℝ))
    (fun n => ((Measurable.of_discrete
      (f := fun u : Λ => min 4 ((1 / ((n : ℝ) + 1)) ^ 2 * ℓ u))).comp hU).aestronglyMeasurable)
    (integrable_const 4)
    (fun _ => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num)
        (mul_nonneg (sq_nonneg _) (hℓ _)))]
      exact min_le_left _ _)
    (Eventually.of_forall fun x => by
      have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2 * ℓ (U x)) atTop (𝓝 0) := by
        have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).mul_const (ℓ (U x))
        rwa [zero_pow two_ne_zero, zero_mul] at h2
      have h3 : Tendsto (fun y : ℝ => min 4 y) (𝓝 0) (𝓝 (min 4 0)) :=
        (continuous_const.min continuous_id).tendsto 0
      rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 4)] at h3
      exact h3.comp h1)
  rwa [integral_zero] at h

theorem cocycleReduction : Statements.CocycleReduction := by
  intro Γ Λ Ω _ _ _ _ _ S hS hFP Y _ _ ρ hρ _ μ _ _ _ _ α hα hc
  obtain ⟨A, -, hAfix⟩ := exists_uniformFixedPointConstant S hS hFP
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · have htriv : ∀ g : Γ, g = 1 := by
      intro g
      have hg : g ∈ Subgroup.closure (S : Set Γ) := by
        rw [hS]
        exact Subgroup.mem_top g
      rw [hS0, Finset.coe_empty, Subgroup.closure_empty] at hg
      exact Subgroup.mem_bot.1 hg
    obtain ⟨o⟩ := (inferInstance : Nonempty Y)
    refine ⟨fun _ => 1, stabilizer ρ o, o, measurable_const, finite_stabilizer ρ hρ o,
      fun u => mem_stabilizer ρ, fun g => ?_⟩
    · have hα1 : ∀ᵐ x ∂μ, α g x = 1 := by
        rw [htriv g]
        exact cocycle_one_ae hc
      filter_upwards [hα1] with x hx
      rw [hx, inv_one, mul_one, mul_one]
      exact Subgroup.one_mem _
  classical
  have hk : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  obtain ⟨o⟩ := (inferInstance : Nonempty Y)
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  let ℓ : Λ → ℝ := fun u => dist o (ρ u o) ^ 2
  have hℓ0 : ∀ u, 0 ≤ ℓ u := fun u => sq_nonneg _
  let R : ℕ → ℝ := fun n => ∑ s ∈ S, ∫ x, min 4 ((1 / ((n : ℝ) + 1)) ^ 2 * ℓ (α s x)) ∂μ
  have hR : Tendsto R atTop (𝓝 0) := by
    have h := tendsto_finsetSum S fun s _ => tendsto_integral_min_mul (μ := μ) (hα s) ℓ hℓ0
    rwa [Finset.sum_const_zero] at h
  have hev : ∀ᶠ n in atTop, A ^ 2 * R n < S.card :=
    (hR.const_mul (A ^ 2)).eventually (gt_mem_nhds (by rw [mul_zero]; exact hk))
  obtain ⟨n, hn⟩ := hev.exists
  set t : ℝ := 1 / ((n : ℝ) + 1)
  have ht : 0 < t := by positivity
  have : Fact (0 < t) := ⟨ht⟩
  let : MeasurableSpace (EuclideanCone Y t) := borel _
  have : BorelSpace (EuclideanCone Y t) := ⟨rfl⟩
  have : SecondCountableTopology (EuclideanCone Y t) :=
    UniformSpace.secondCountable_of_separable _
  let o' : EuclideanCone Y t := EuclideanCone.mk 1 o
  have ho' : o' = EuclideanCone.mk 1 o := rfl
  let ρ' : Λ →* (EuclideanCone Y t ≃ᵢ EuclideanCone Y t) := EuclideanCone.isometryHom.comp ρ
  have hρ' : ∀ u x, ρ' u x = EuclideanCone.map (ρ u) x := fun u x => rfl
  have hbound : ∀ u : Λ, dist o' (ρ' u o') ^ 2 ≤ min 4 (t ^ 2 * ℓ u) := by
    intro u
    have e : ρ' u o' = EuclideanCone.mk 1 (ρ u o) := EuclideanCone.map_mk (ρ u) 1 o
    rw [e]
    have h0 := dist_nonneg (x := o') (y := EuclideanCone.mk 1 (ρ u o))
    refine le_min ?_ ?_
    · have h1 : dist o' (EuclideanCone.mk 1 (ρ u o)) ≤ 2 := by
        rw [ho', EuclideanCone.dist_mk zero_le_one zero_le_one]
        have h2 := cosineDist_le_add zero_le_one zero_le_one (truncatedDist t o (ρ u o))
        linarith
      nlinarith
    · have h2 := EuclideanCone.sq_dist_mk_le (t := t) zero_le_one zero_le_one o (ρ u o)
      refine h2.trans (le_of_eq ?_)
      show (1 - 1) ^ 2 + 1 * 1 * (t * dist o (ρ u o)) ^ 2 = t ^ 2 * dist o (ρ u o) ^ 2
      ring
  have hmeas : ∀ g, AEStronglyMeasurable (fun x => dist o' (ρ' (α g x) o') ^ 2) μ :=
    fun g => ((Measurable.of_discrete (f := fun u : Λ => dist o' (ρ' u o') ^ 2)).comp
      (hα g)).aestronglyMeasurable
  have hint : ∀ g, Integrable (fun x => dist o' (ρ' (α g x) o') ^ 2) μ := fun g =>
    Integrable.mono' (integrable_const (4 : ℝ)) (hmeas g) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (hbound _).trans (min_le_left _ _))
  let Φ := L2Map.inducedHom (μ := μ) (o := o') ρ' hα hint hc
  obtain ⟨P, hPfix, hPle⟩ := hAfix (l2Space μ (coneSpace Y t) o') Φ
    (SeparationQuotient.mk (L2Map.const o'))
  obtain ⟨f, rfl⟩ := SeparationQuotient.surjective_mk P
  have hfix : ∀ g, Φ g (SeparationQuotient.mk f) = SeparationQuotient.mk f := hPfix
  have hequiv : ∀ g, ∀ᵐ x ∂μ, f.toFun (g • x) = ρ' (α g x) (f.toFun x) :=
    L2Map.ae_equivariant_of_fixed ρ' hα hint hc f hfix
  have hdist : dist (L2Map.const (μ := μ) o') f ^ 2 < 1 := by
    have e : ∀ s ∈ S, dist (SeparationQuotient.mk (L2Map.const (μ := μ) o'))
        (Φ s (SeparationQuotient.mk (L2Map.const o'))) ^ 2 =
          ∫ x, dist o' (ρ' (α s x) o') ^ 2 ∂μ := by
      intro s _
      rw [L2Map.inducedHom_mk, SeparationQuotient.dist_mk, L2Map.dist_const_actMap_sq]
    have h1 : (S.card : ℝ) * dist (L2Map.const (μ := μ) o') f ^ 2 ≤
        A ^ 2 * ∑ s ∈ S, ∫ x, dist o' (ρ' (α s x) o') ^ 2 ∂μ := by
      rw [← Finset.sum_congr rfl e, ← SeparationQuotient.dist_mk]
      exact hPle
    have h2 : ∑ s ∈ S, ∫ x, dist o' (ρ' (α s x) o') ^ 2 ∂μ ≤ R n := by
      refine Finset.sum_le_sum fun s _ => integral_mono (hint s) ?_ fun x => hbound _
      exact Integrable.mono' (integrable_const (4 : ℝ))
        ((Measurable.of_discrete (f := fun u : Λ => min 4 (t ^ 2 * ℓ u))).comp
          (hα s)).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num)
            (mul_nonneg (sq_nonneg _) (hℓ0 _)))]
          exact min_le_left _ _)
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg A))
    have h4 : (S.card : ℝ) * dist (L2Map.const (μ := μ) o') f ^ 2 < S.card * 1 := by linarith
    exact lt_of_mul_lt_mul_left h4 hk.le
  have hradm : Measurable fun x => EuclideanCone.radius (f.toFun x) :=
    EuclideanCone.continuous_radius.measurable.comp f.measurable
  have hradinv : ∀ g : Γ, ∀ᵐ x ∂μ, EuclideanCone.radius (f.toFun (g • x)) =
      EuclideanCone.radius (f.toFun x) := fun g => by
    filter_upwards [hequiv g] with x hx
    rw [hx, hρ', EuclideanCone.radius_map]
  obtain ⟨r₀, hr₀⟩ := ae_eq_const_of_ae_invariant hradm hradinv
  have hr₀pos : 0 < r₀ := by
    by_contra hle
    push Not at hle
    have htip : ∀ᵐ x ∂μ, f.toFun x = EuclideanCone.tip (Y := Y) (t := t) := by
      filter_upwards [hr₀] with x hx
      exact EuclideanCone.eq_tip_of_radius_le (hx.trans_le hle)
    have h1 : dist (L2Map.const (μ := μ) o') f ^ 2 = 1 := by
      rw [L2Map.dist_sq]
      have e : ∀ᵐ x ∂μ,
          dist ((L2Map.const o' : L2Map μ (coneSpace Y t) o').toFun x) (f.toFun x) ^ 2 = 1 := by
        filter_upwards [htip] with x hx
        rw [hx, L2Map.const_toFun, EuclideanCone.dist_tip, ho', EuclideanCone.radius_mk zero_le_one,
          one_pow]
      rw [integral_congr_ae e, integral_const, probReal_univ, one_smul]
    linarith
  let F : Ω → Y := fun x => EuclideanCone.dir (t := t) o (f.toFun x)
  have hFm : Measurable F := (EuclideanCone.measurable_dir (t := t) o).comp f.measurable
  have hFe : ∀ g, ∀ᵐ x ∂μ, F (g • x) = ρ (α g x) (F x) := fun g => by
    filter_upwards [hequiv g, hr₀] with x hx hrx
    show EuclideanCone.dir (t := t) o (f.toFun (g • x)) =
      ρ (α g x) (EuclideanCone.dir (t := t) o (f.toFun x))
    rw [hx, hρ', EuclideanCone.dir_map o _ (by rw [hrx]; exact hr₀pos)]
  obtain ⟨E, -, hEae, hE⟩ := exists_transfer_of_equivariant ρ hρ α hFm hFe
  have : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x₀, hx₀⟩ := hEae.exists
  obtain ⟨h, hhm, -, hhL⟩ := hE x₀ hx₀
  exact ⟨h, stabilizer ρ (F x₀), F x₀, hhm, finite_stabilizer ρ hρ _, fun u => mem_stabilizer ρ,
    hhL⟩

end

end B0108

module

public import B0175.Entropy.RecodedFactors
public import B0175.Entropy.ProductFreeness

@[expose] public section

namespace B0175

open B0080

open Filter Topology MeasureTheory Lueck

variable (S : Lueck.Setting)

instance nonempty_rightTransversal : Nonempty (rightTransversal S) :=
  ⟨⟨1, one_mem_rightTransversal S⟩⟩

noncomputable abbrev transversalRank : ℕ :=
  Nat.card (rightTransversal S) * Module.finrank (ZMod S.p) S.F

theorem transversalRank_pos : 0 < transversalRank S :=
  Nat.mul_pos Nat.card_pos (finrank_pos S)

noncomputable def transversalIndex :
    Fin (transversalRank S) ≃ rightTransversal S × Fin (Module.finrank (ZMod S.p) S.F) :=
  finProdFinEquiv.symm.trans
    ((Finite.equivFin (rightTransversal S)).symm.prodCongr (Equiv.refl _))

noncomputable def transversalCoordinates :
    (Fin (transversalRank S) → ZMod S.p) ≃+ (rightTransversal S → S.F) where
  toFun x t := fieldCoordinates S fun i => x ((transversalIndex S).symm (t, i))
  invFun f n := (fieldCoordinates S).symm (f (transversalIndex S n).1) (transversalIndex S n).2
  left_inv x := by
    funext n
    simp only [AddEquiv.symm_apply_apply, Prod.mk.eta, Equiv.symm_apply_apply]
  right_inv f := by
    funext t
    simp only [Equiv.apply_symm_apply]
    exact (fieldCoordinates S).apply_symm_apply (f t)
  map_add' x y := by
    funext t
    exact map_add (fieldCoordinates S) (fun i => x ((transversalIndex S).symm (t, i)))
      (fun i => y ((transversalIndex S).symm (t, i)))

open Classical in
noncomputable def recodedWeight (T : Set ℕ) (k : ℕ) : ℝ :=
  if k ∈ T then Real.log S.q * solutionDensity S (levelIndex S k) else 0

theorem recodedWeight_nonneg (T : Set ℕ) (k : ℕ) : 0 ≤ recodedWeight S T k := by
  by_cases hk : k ∈ T
  · simp only [recodedWeight, ite_eq_left hk]
    exact mul_nonneg (log_q_pos S).le
      ((div_pos one_pos (index_K_pos S _)).le.trans (inv_index_le_solutionDensity S _))
  · simp [recodedWeight, hk]

theorem ofReal_recodedWeight (T : Set ℕ) (k : ℕ) :
    ENNReal.ofReal (recodedWeight S T k) = ENNReal.ofReal ((S.q : ℝ) ^ 2) *
      T.indicator (fun k => ENNReal.ofReal (levelWeight S k)) k := by
  by_cases hk : k ∈ T
  · rw [Set.indicator_of_mem hk, ← ENNReal.ofReal_mul (q_sq_pos S).le]
    congr 1
    simp only [recodedWeight, ite_eq_left hk, levelWeight]
    rw [mul_div_assoc', mul_comm ((S.q : ℝ) ^ 2), mul_div_assoc, div_self (q_sq_pos S).ne',
      mul_one]
  · simp [recodedWeight, hk]

theorem tsum_ofReal_recodedWeight (a : ENNReal) :
    ∃ T : Set ℕ, ∑' k, ENNReal.ofReal (recodedWeight S T k) = a := by
  obtain ⟨T, hT⟩ := exists_levelWeight_subseries S (a / ENNReal.ofReal ((S.q : ℝ) ^ 2))
  refine ⟨T, ?_⟩
  have h0 : ENNReal.ofReal ((S.q : ℝ) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (q_sq_pos S)).ne'
  have ht : ENNReal.ofReal ((S.q : ℝ) ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  simp_rw [ofReal_recodedWeight]
  rw [ENNReal.tsum_mul_left, hT, div_eq_mul_inv, mul_comm a, ← mul_assoc,
    ENNReal.mul_inv_cancel h0 ht, one_mul]

variable {S} {Γ : Type*} [Group Γ] {θ : Γ →* ExtendedGroup S} (hθ : Function.Injective θ)
  (hpos : ∀ s, ∀ h ∈ S.H, positionEmbedding S s h ∈ θ.range)

noncomputable def positionLift (k : ℕ) : S.H →* Γ :=
  (MonoidHom.ofInjective hθ).symm.toMonoidHom.comp
    (((positionEmbedding S (FreeGroup.of 0 ^ k)).comp S.H.subtype).codRestrict θ.range
      fun h => hpos _ h h.2)

theorem apply_positionLift (k : ℕ) (h : S.H) :
    θ (positionLift hθ hpos k h) = positionEmbedding S (FreeGroup.of 0 ^ k) h := by
  have e := congrArg Subtype.val ((MonoidHom.ofInjective hθ).apply_symm_apply
    ⟨positionEmbedding S (FreeGroup.of 0 ^ k) h, hpos _ h h.2⟩)
  rw [MonoidHom.ofInjective_apply] at e
  exact e

theorem comp_positionLift (k : ℕ) :
    θ.comp (positionLift hθ hpos k) =
      (positionEmbedding S (FreeGroup.of 0 ^ k)).comp S.H.subtype :=
  MonoidHom.ext fun h => apply_positionLift hθ hpos k h

theorem positionLift_injective (k : ℕ) : Function.Injective (positionLift hθ hpos k) := by
  intro h h' e
  have e' := congrArg θ e
  rw [apply_positionLift, apply_positionLift] at e'
  exact Subtype.ext (positionEmbedding_injective S _ e')

noncomputable abbrev freePosition (k : ℕ) : Subgroup Γ := (positionLift hθ hpos k).range

noncomputable abbrev freeLimitFactor (k : ℕ) :
    AddSubgroup (freePosition hθ hpos k → Fin (transversalRank S) → ZMod S.p) :=
  recodedLimitFactor (positionLift_injective hθ hpos k) (transversalCoordinates S)
    (levelIndex S k)

noncomputable abbrev freeLimitSubshift : AddSubgroup (Γ → ℕ → ZMod S.p) :=
  productSubshift (transversalRank S) (freePosition hθ hpos) (freeLimitFactor hθ hpos)

theorem isClosed_freeLimitSubshift :
    IsClosed (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) :=
  isClosed_productSubshift _ _ fun _ => isClosed_recodedLimitFactor _ _ _

theorem shift_mem_freeLimitSubshift (g : Γ) {x : Γ → ℕ → ZMod S.p}
    (hx : x ∈ freeLimitSubshift hθ hpos) : (fun h => x (g⁻¹ * h)) ∈ freeLimitSubshift hθ hpos :=
  shift_mem_productSubshift g hx

theorem infinite_quotient_freePosition
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range) (k : ℕ) :
    Infinite (Γ ⧸ freePosition hθ hpos k) := by
  choose z hz using fun l : ℕ => hE (FreeGroup.of (1 : Fin 2) ^ (l : ℤ))
  refine Infinite.of_injective (fun l : ℕ => ((z l : Γ) : Γ ⧸ freePosition hθ hpos k))
    fun l l' h => ?_
  rw [QuotientGroup.eq] at h
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 h
  have h1 := congrArg θ ha
  rw [apply_positionLift, map_mul, map_inv, hz, hz] at h1
  have h2 := congrArg Monoid.Coprod.snd h1
  rw [snd_positionEmbedding, ← map_inv, ← map_mul, Monoid.Coprod.snd_apply_inr, ← zpow_neg,
    ← zpow_add] at h2
  have h3 := congrArg FreeGroup.norm h2
  rw [FreeGroup.norm_of_zpow] at h3
  simp at h3
  omega

include hθ in
theorem eventually_notMem_freePosition_sup (hH : ∀ g, baseProjection S (θ g) ∈ S.H) (T : Set ℕ)
    (k : ℕ) {g : Γ} (hg : g ∉ freePosition hθ hpos k) :
    ∀ᶠ j in atTop, g ∉ freePosition hθ hpos k ⊔
      (depthChain S (subseriesDepth S T) j).comap θ := by
  have hd : θ g ∉ (positionEmbedding S (FreeGroup.of 0 ^ k)).range := by
    rintro ⟨a, ha⟩
    have hb : baseProjection S (positionEmbedding S (FreeGroup.of 0 ^ k) a) = a :=
      DFunLike.congr_fun (baseProjection_comp_positionEmbedding S _) a
    have haH : a ∈ S.H := by
      rw [← hb, ha]
      exact hH g
    apply hg
    refine ⟨⟨a, haH⟩, hθ ?_⟩
    rw [apply_positionLift, ← ha]
  have h1 : (freePosition hθ hpos k).map θ ≤ (positionEmbedding S (FreeGroup.of 0 ^ k)).range := by
    rintro _ ⟨x, ⟨h, rfl⟩, rfl⟩
    exact ⟨h, (apply_positionLift hθ hpos k h).symm⟩
  filter_upwards [eventually_notMem_sup_depthChain S (subseriesDepth S T) _ hd] with j hj hmem
  apply hj
  have h2 := Subgroup.mem_map_of_mem θ hmem
  rw [Subgroup.map_sup] at h2
  exact sup_le_sup h1 (Subgroup.map_comap_le _ _) h2

theorem comap_positionLift_depthChain (T : Set ℕ) (k j : ℕ) :
    ((depthChain S (subseriesDepth S T) j).comap θ).comap (positionLift hθ hpos k) =
      (S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (subseriesDepth S T) j
        (FreeGroup.of 0 ^ k))).subgroupOf S.H := by
  rw [Subgroup.comap_comap, comp_positionLift, ← Subgroup.comap_comap,
    comap_positionEmbedding_depthChain]
  rfl

include hθ in
theorem isResidualChain_comap_depthChain (T : Set ℕ) :
    IsResidualChain fun j => (depthChain S (subseriesDepth S T) j).comap θ := by
  refine ⟨fun j => (depthChain_normal S _ j).comap θ, fun j => ?_, fun i j hij =>
    Subgroup.comap_mono (depthChain_antitone S _ hij), ?_⟩
  · obtain ⟨e, he⟩ := hasPowerIndex_depthChain S (subseriesDepth S T) j
    refine ⟨?_⟩
    rw [Subgroup.index_comap]
    intro h0
    have hd := (depthChain S (subseriesDepth S T) j).relIndex_dvd_index_of_normal θ.range
    rw [h0, he] at hd
    exact pow_ne_zero e S.prime.out.ne_zero (Nat.eq_zero_of_zero_dvd hd)
  · rw [← Subgroup.comap_iInf, iInf_depthChain, MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff θ).2 hθ

theorem hasPowerIndex_comap_depthChain (T : Set ℕ) (j : ℕ) :
    HasPowerIndex S.p ((depthChain S (subseriesDepth S T) j).comap θ) := by
  obtain ⟨e, he⟩ := hasPowerIndex_depthChain S (subseriesDepth S T) j
  have hd := (depthChain S (subseriesDepth S T) j).relIndex_dvd_index_of_normal θ.range
  rw [he] at hd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow S.prime.out).1 hd
  exact ⟨m, by rw [Subgroup.index_comap, hm]⟩

theorem coordinateSoficEntropy_freeLimitSubshift_eq
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)
    (hH : ∀ g, baseProjection S (θ g) ∈ S.H) (T : Set ℕ) {μ : Measure (Γ → ℕ → ZMod S.p)}
    [IsProbabilityMeasure μ]
    (hμX : μ (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) = 1)
    (hinv : ∀ y ∈ freeLimitSubshift hθ hpos, μ.map (· + y) = μ) :
    coordinateSoficMeasureEntropy μ (fun j => (depthChain S (subseriesDepth S T) j).comap θ) =
        ((∑' k, ENNReal.ofReal (recodedWeight S T k) : ENNReal) : EReal) ∧
      coordinateSoficTopologicalEntropy (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p))
        (fun j => (depthChain S (subseriesDepth S T) j).comap θ) =
        ((∑' k, ENNReal.ofReal (recodedWeight S T k) : ENNReal) : EReal) := by
  have : ∀ k, Infinite (Γ ⧸ freePosition hθ hpos k) := infinite_quotient_freePosition hθ hpos hE
  have hres := isResidualChain_comap_depthChain hθ T
  have : ∀ j, ((depthChain S (subseriesDepth S T) j).comap θ).Normal := hres.1
  have : ∀ j, ((depthChain S (subseriesDepth S T) j).comap θ).FiniteIndex := hres.2.1
  have hδf := isDepthFunction_subseriesDepth S T
  have hφ := positionLift_injective hθ hpos
  have hc := comap_positionLift_depthChain hθ hpos T
  refine coordinateSoficEntropy_productSubshift_eq (transversalRank_pos S)
    (L := freePosition hθ hpos) (Y := freeLimitFactor hθ hpos) ?_
    (fun k => recodedGridWindow (hφ k))
    (fun k => recodedGridPattern (hφ k) (transversalCoordinates S)) ?_ ?_
    (fun j k => recodedLowerApproximant
      (β := fun j => chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))
      (hφ k) (transversalCoordinates S) (levelIndex S k) j)
    ?_ ?_ ?_ ?_ ?_ (recodedWeight S T) (recodedWeight_nonneg S T) ?_ ?_
  · exact fun k l₀ y hy => shift_mem_recodedLimitFactor (hφ k) _ _ l₀ hy
  · exact fun k => recodedLimitFactor_subset_finiteTypeSubshift (hφ k) _ _
  · exact fun k g hg => eventually_notMem_freePosition_sup hθ hpos hH T k hg
  · exact fun j k l₀ y hy => shift_mem_recodedLowerApproximant (hφ k) _ _ j l₀ hy
  · exact fun j k y hy m hm l =>
      periodic_of_mem_recodedLowerApproximant (hφ k) _ (fun j => hc k j) _ j hy m hm l
  · exact fun k F => image_restrict_recodedLowerApproximant_eventually (hφ k) _
      (eventually_levelIndex_le_chainDepth S T k) F
  · exact hμX
  · exact hinv
  · intro k
    by_cases hk : k ∈ T
    · simp only [recodedWeight, ite_eq_left hk]
      exact tendsto_lower_recoded_of_eventually_eq (hφ k) _ (fun j => hc k j)
        (eventually_chainDepth_eq _ _ (freeChain_antitone S) hδf (subseriesDepth_of_mem S hk))
        (tendsto_solutionDensity S _)
    · simp only [recodedWeight, ite_eq_right hk]
      exact tendsto_lower_recoded_of_tendsto_atTop (hφ k) _ (fun j => hc k j) _
        (tendsto_chainDepth _ _ (freeChain_antitone S) hδf (subseriesDepth_of_notMem S hk))
  · intro k
    by_cases hk : k ∈ T
    · simp only [recodedWeight, ite_eq_left hk]
      exact tendsto_upper_recoded_of_eventually_eq (hφ k) _ (fun j => hc k j)
        (eventually_chainDepth_eq _ _ (freeChain_antitone S) hδf (subseriesDepth_of_mem S hk))
        (tendsto_solutionDensity S _)
    · simp only [recodedWeight, ite_eq_right hk]
      exact tendsto_upper_recoded_of_tendsto_atTop (hφ k) _ (fun j => hc k j)
        (tendsto_chainDepth _ _ (freeChain_antitone S) hδf (subseriesDepth_of_notMem S hk))

theorem infinite_freeLimitFactor (k : ℕ) : Infinite (freeLimitFactor hθ hpos k) := by
  have := infinite_limitSubspace S (levelIndex S k)
  let e := Equiv.subtypeEquiv ((Equiv.ofBijective _ (transportMap_bijective
    (freePosition hθ hpos k) (MonoidHom.ofInjective (positionLift_injective hθ hpos k))
    (transversalCoordinates S))).trans (recoding (isComplement_rightTransversal S)).toEquiv)
    (q := fun f => f ∈ limitSubspace S (levelIndex S k)) fun _ => Iff.rfl
  exact Infinite.of_injective e.symm e.symm.injective

include hθ in
theorem exists_conj_notMem_freePosition
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range) (g : Γ) (hg : g ≠ 1) :
    ∃ c : Γ, c⁻¹ * g * c ∉ freePosition hθ hpos 0 := by
  by_cases hL : g ∈ freePosition hθ hpos 0
  · obtain ⟨a, rfl⟩ := hL
    have ha : (a : S.G) ≠ 1 := by
      intro h1
      apply hg
      rw [show a = 1 from Subtype.ext h1, map_one]
    obtain ⟨s₀, hs₀⟩ := hE (FreeGroup.of 0)
    refine ⟨s₀⁻¹, ?_⟩
    rintro ⟨b, hb⟩
    apply conj_notMem_range_positionEmbedding S (FreeGroup.of 0 ^ 0) ha
    refine ⟨b, ?_⟩
    have h1 := congrArg θ hb
    rw [inv_inv, map_mul, map_mul, map_inv, apply_positionLift, apply_positionLift, hs₀] at h1
    exact h1
  · exact ⟨1, by simpa using hL⟩

theorem essentially_free_freeLimitSubshift [Countable Γ]
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)
    {μ : Measure (Γ → ℕ → ZMod S.p)} [IsProbabilityMeasure μ]
    (hinv : ∀ y ∈ freeLimitSubshift hθ hpos, μ.map (fun x => x + y) = μ) {g : Γ} (hg : g ≠ 1) :
    μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0 := by
  obtain ⟨c, hc⟩ := exists_conj_notMem_freePosition hθ hpos hE g hg
  have := infinite_freeLimitFactor hθ hpos 0
  have h0 := relIndex_coordinateShiftFixedPoints_productSubshift (A := ZMod S.p)
    (d := transversalRank S) (L := freePosition hθ hpos) (Y := freeLimitFactor hθ hpos)
    (fun l₀ y hy => shift_mem_recodedLimitFactor (positionLift_injective hθ hpos 0) _ _ l₀ hy)
    hc (le_refl (transversalRank S))
  exact measure_eq_zero_of_relIndex_eq_zero hinv (measurableSet_shiftFixedPoints S g)
    (AddSubgroup.relIndex_eq_zero_of_le_left
      (shiftFixedPoints_le_coordinateShiftFixedPoints g (transversalRank S)) h0)

theorem every_value_of_free [Countable Γ]
    (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)
    (hH : ∀ g, baseProjection S (θ g) ∈ S.H) :
    ∃ μ : Measure (Γ → ℕ → ZMod S.p),
      IsProbabilityMeasure μ ∧ μ (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) = 1 ∧
      (∀ y ∈ freeLimitSubshift hθ hpos, μ.map (fun x => x + y) = μ) ∧
      (∀ g : Γ, g ≠ 1 → μ {x | ∀ h, x (g⁻¹ * h) = x h} = 0) ∧
      ∀ a : ENNReal, ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧
        coordinateSoficMeasureEntropy μ c = a ∧
        coordinateSoficTopologicalEntropy
          (freeLimitSubshift hθ hpos : Set (Γ → ℕ → ZMod S.p)) c = a := by
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (freeLimitSubshift hθ hpos)
    (isClosed_freeLimitSubshift hθ hpos)
  refine ⟨μ, hμ, hμX, hinv, fun g hg => essentially_free_freeLimitSubshift hθ hpos hE hinv hg,
    fun a => ?_⟩
  obtain ⟨T, hTa⟩ := tsum_ofReal_recodedWeight S a
  have h := coordinateSoficEntropy_freeLimitSubshift_eq hθ hpos hE hH T hμX hinv
  rw [hTa] at h
  exact ⟨_, isResidualChain_comap_depthChain hθ T, hasPowerIndex_comap_depthChain T, h.1, h.2⟩

end B0175

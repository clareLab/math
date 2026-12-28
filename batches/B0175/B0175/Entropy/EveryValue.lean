module

public import B0175.Chains.Separation
public import B0175.Entropy.Weights
public import B0175.Entropy.ProductSubshiftEntropy
public import B0175.Entropy.GridSubshift
public import B0175.Entropy.Haar
public import Mathlib.SetTheory.Cardinal.Free

@[expose] public section

namespace B0175

open B0080

open Filter Topology MeasureTheory Lueck

instance countable_coprod {M N : Type*} [Monoid M] [Monoid N] [Countable M] [Countable N] :
    Countable (Monoid.Coprod M N) := by
  have : Countable (FreeMonoid (M ⊕ N)) :=
    (@FreeMonoid.toListEquiv (M ⊕ N)).injective.countable
  exact Monoid.Coprod.mk_surjective.countable

instance borelSpace_zmod (n : ℕ) : BorelSpace (ZMod n) :=
  ⟨borel_eq_top_of_discrete.symm⟩

theorem pow_injective_of_zero : Function.Injective fun k : ℕ => FreeGroup.of (0 : Fin 2) ^ k := by
  intro k l h
  have h' := congrArg FreeGroup.norm h
  simp only at h'
  rw [← zpow_natCast, ← zpow_natCast, FreeGroup.norm_of_zpow, FreeGroup.norm_of_zpow] at h'
  simpa using h'

variable (S : Lueck.Setting)

instance countable_baseGroup : Countable (BaseGroup S) := inferInstanceAs (Countable S.G)

noncomputable def subseriesDepth (T : Set ℕ) (s : FreeGroup (Fin 2)) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : k ∈ T) (_ : s = FreeGroup.of 0 ^ k), (levelIndex S k : ℕ∞)

theorem subseriesDepth_of_mem {T : Set ℕ} {k : ℕ} (hk : k ∈ T) :
    subseriesDepth S T (FreeGroup.of 0 ^ k) = levelIndex S k := by
  apply le_antisymm
  · exact iInf₂_le_of_le k hk (iInf_le_of_le rfl le_rfl)
  · refine le_iInf₂ fun k' _ => le_iInf fun e => ?_
    rw [pow_injective_of_zero e]

theorem subseriesDepth_of_notMem {T : Set ℕ} {k : ℕ} (hk : k ∉ T) :
    subseriesDepth S T (FreeGroup.of 0 ^ k) = ⊤ :=
  iInf_eq_top.2 fun k' => iInf_eq_top.2 fun hk' => iInf_eq_top.2 fun e =>
    (hk (by rw [pow_injective_of_zero e]; exact hk')).elim

theorem exists_of_subseriesDepth_ne_top {T : Set ℕ} {s : FreeGroup (Fin 2)}
    (h : subseriesDepth S T s ≠ ⊤) : ∃ k ∈ T, s = FreeGroup.of 0 ^ k := by
  by_contra hc
  exact h (iInf_eq_top.2 fun k => iInf_eq_top.2 fun hk => iInf_eq_top.2 fun e =>
    absurd ⟨k, hk, e⟩ hc)

theorem isDepthFunction_subseriesDepth (T : Set ℕ) :
    IsDepthFunction (freeChain S) (subseriesDepth S T) := by
  refine isDepthFunction_of_finite _ _ (freeChain_antitone S) (iInf_freeChain S) fun i => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_levelIndex S).eventually_ge_atTop i)
  refine ((Finset.range N).finite_toSet.image fun k => FreeGroup.of (0 : Fin 2) ^ k).subset ?_
  intro s hs
  obtain ⟨k, hk, rfl⟩ := exists_of_subseriesDepth_ne_top S (ne_top_of_lt hs)
  refine ⟨k, ?_, rfl⟩
  have hs' : (levelIndex S k : ℕ∞) < i := by
    rwa [Set.mem_ofPred_eq, subseriesDepth_of_mem S hk] at hs
  have hlt : levelIndex S k < i := by exact_mod_cast hs'
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hNk
  exact absurd (hN k (not_lt.1 hNk)) (not_le.2 hlt)

noncomputable def fieldCoordinates :
    (Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p) ≃+ S.F :=
  (Module.finBasis (ZMod S.p) S.F).equivFun.symm.toAddEquiv

theorem finrank_pos : 0 < Module.finrank (ZMod S.p) S.F := Module.finrank_pos

variable {Γ : Type*} [Group Γ] {θ : ExtendedGroup S →* Γ} (hθ : Function.Injective θ)

include hθ in
theorem comp_positionEmbedding_injective (k : ℕ) :
    Function.Injective (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ k))) :=
  hθ.comp (positionEmbedding_injective S _)

variable (θ) in
noncomputable abbrev positionSubgroup (k : ℕ) : Subgroup Γ :=
  (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ k))).range

noncomputable abbrev limitFactor (k : ℕ) :
    AddSubgroup (positionSubgroup S θ k → Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p) :=
  transport (positionSubgroup S θ k)
    (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ k))
    (fieldCoordinates S) (limitSubspace S (levelIndex S k))

noncomputable abbrev limitSubshift : AddSubgroup (Γ → ℕ → ZMod S.p) :=
  productSubshift (Module.finrank (ZMod S.p) S.F) (positionSubgroup S θ) (limitFactor S hθ)

theorem shift_mem_limitFactor (k : ℕ) (l₀ : positionSubgroup S θ k)
    {y : positionSubgroup S θ k → Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p}
    (hy : y ∈ limitFactor S hθ k) : (fun l => y (l₀ * l)) ∈ limitFactor S hθ k := by
  unfold limitFactor at hy ⊢
  refine shift_mem_transport ?_ l₀ hy
  intro g₀ f hf
  exact shift_mem_limitSubspace _ hf g₀

theorem limitFactor_subset_finiteTypeSubshift (k : ℕ) :
    (limitFactor S hθ k : Set (positionSubgroup S θ k →
      Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p)) ⊆
      finiteTypeSubshift (positionSubgroup S θ k)
        (transportWindow S (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ k)))
        (transportPattern S (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ k))
          (fieldCoordinates S)) := by
  intro y hy
  rw [finiteTypeSubshift_transportPattern]
  unfold limitFactor at hy
  exact limitSubspace_le_gridPolynomials _ hy

theorem isClosed_limitSubshift :
    IsClosed (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) :=
  isClosed_productSubshift _ _ fun _ => isClosed_transport_limitSubspace _

theorem shift_mem_limitSubshift (g : Γ) {x : Γ → ℕ → ZMod S.p} (hx : x ∈ limitSubshift S hθ) :
    (fun h => x (g⁻¹ * h)) ∈ limitSubshift S hθ :=
  shift_mem_productSubshift g hx

include hθ in
theorem infinite_quotient_positionSubgroup (k : ℕ) : Infinite (Γ ⧸ positionSubgroup S θ k) := by
  refine Infinite.of_injective (fun l : ℕ =>
    ((θ (Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2) ^ (l : ℤ)))) :
      Γ ⧸ positionSubgroup S θ k)) fun l l' h => ?_
  rw [QuotientGroup.eq] at h
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.1 h
  rw [MonoidHom.comp_apply, ← map_inv, ← map_mul] at ha
  have h1 := congrArg Monoid.Coprod.snd (hθ ha)
  rw [snd_positionEmbedding, ← map_inv, ← map_mul, Monoid.Coprod.snd_apply_inr, ← zpow_neg,
    ← zpow_add] at h1
  have h2 := congrArg FreeGroup.norm h1
  rw [FreeGroup.norm_of_zpow] at h2
  simp at h2
  omega

open Pointwise in
theorem eventually_notMem_sup_of_comap {c : ℕ → Subgroup Γ} [∀ j, (c j).Normal]
    (hc : Antitone c) {R : ℕ → Subgroup (ExtendedGroup S)} (hcR : ∀ j, (c j).comap θ = R j)
    (hsup : ⨅ j, (θ.range ⊔ c j) = θ.range) (s : FreeGroup (Fin 2))
    (hR : ∀ d ∉ (positionEmbedding S s).range,
      ∀ᶠ j in atTop, d ∉ (positionEmbedding S s).range ⊔ R j)
    {g : Γ} (hg : g ∉ (θ.comp (positionEmbedding S s)).range) :
    ∀ᶠ j in atTop, g ∉ (θ.comp (positionEmbedding S s)).range ⊔ c j := by
  by_cases hgθ : g ∈ θ.range
  · obtain ⟨d, rfl⟩ := hgθ
    have hd : d ∉ (positionEmbedding S s).range := by
      rintro ⟨a, rfl⟩
      exact hg ⟨a, rfl⟩
    filter_upwards [hR d hd] with j hj hmem
    have hm : θ d ∈ ((θ.comp (positionEmbedding S s)).range : Set Γ) * (c j : Set Γ) := by
      rw [← Subgroup.mul_normal]
      exact hmem
    obtain ⟨y, ⟨a, rfl⟩, k, hk, e⟩ := Set.mem_mul.1 hm
    have hk' : θ ((positionEmbedding S s a)⁻¹ * d) ∈ c j := by
      rw [map_mul, map_inv, ← e, MonoidHom.comp_apply, inv_mul_cancel_left]
      exact hk
    have hr : (positionEmbedding S s a)⁻¹ * d ∈ R j := by
      rw [← hcR j]
      exact hk'
    apply hj
    have e' : d = positionEmbedding S s a * ((positionEmbedding S s a)⁻¹ * d) := by group
    rw [e']
    exact Subgroup.mul_mem_sup ⟨a, rfl⟩ hr
  · have h1 : g ∉ ⨅ j, (θ.range ⊔ c j) := by
      rw [hsup]
      exact hgθ
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, g ∉ θ.range ⊔ c j₀ := by
      by_contra hc'
      push Not at hc'
      exact h1 (Subgroup.mem_iInf.2 hc')
    filter_upwards [eventually_ge_atTop j₀] with j hj hmem
    exact hj₀ (sup_le_sup (fun _ ⟨a, ha⟩ => ⟨positionEmbedding S s a, ha⟩) (hc hj) hmem)


open Classical in
noncomputable def subseriesWeight (T : Set ℕ) (k : ℕ) : ℝ :=
  if k ∈ T then levelWeight S k else 0

theorem subseriesWeight_nonneg (T : Set ℕ) (k : ℕ) : 0 ≤ subseriesWeight S T k := by
  by_cases hk : k ∈ T
  · simp only [subseriesWeight, ite_eq_left hk]
    exact (levelWeight_pos S k).le
  · simp [subseriesWeight, hk]

theorem tsum_subseriesWeight (T : Set ℕ) :
    ∑' k, ENNReal.ofReal (subseriesWeight S T k) =
      ∑' k, T.indicator (fun k => ENNReal.ofReal (levelWeight S k)) k := by
  refine tsum_congr fun k => ?_
  by_cases hk : k ∈ T
  · simp [subseriesWeight, hk]
  · simp [subseriesWeight, hk]

include hθ in
theorem tendsto_lower_subseries (T : Set ℕ) {k : ℕ} {c : ℕ → Subgroup Γ} [∀ j, (c j).Normal]
    (hcomap : ∀ j, (c j).comap (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ k))) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))) :
    Tendsto (fun j => Real.log (Nat.card (lowerApproximant
      (β := fun j => chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))
      (comp_positionEmbedding_injective S hθ k) (fieldCoordinates S) (levelIndex S k) j)) /
        ((c j).subgroupOf (positionSubgroup S θ k)).index) atTop
      (𝓝 (subseriesWeight S T k)) := by
  have hδf := isDepthFunction_subseriesDepth S T
  by_cases hk : k ∈ T
  · simp only [subseriesWeight, ite_eq_left hk]
    exact tendsto_lower_of_eventually_eq (comp_positionEmbedding_injective S hθ k)
      (fieldCoordinates S) hcomap
      (eventually_chainDepth_eq _ _ (freeChain_antitone S) hδf (subseriesDepth_of_mem S hk))
      (tendsto_solutionDensity S _)
  · simp only [subseriesWeight, ite_eq_right hk]
    exact tendsto_lower_of_tendsto_atTop (comp_positionEmbedding_injective S hθ k)
      (fieldCoordinates S) hcomap _
      (tendsto_chainDepth _ _ (freeChain_antitone S) hδf (subseriesDepth_of_notMem S hk))

include hθ in
theorem tendsto_upper_subseries (T : Set ℕ) {k : ℕ} {c : ℕ → Subgroup Γ} [∀ j, (c j).Normal]
    (hcomap : ∀ j, (c j).comap (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ k))) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))) :
    Tendsto (fun j => Real.log (Nat.card (periodicPoints (positionSubgroup S θ k) (c j)
      (finiteTypeSubshift (positionSubgroup S θ k)
        (transportWindow S (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ k)))
        (transportPattern S (MonoidHom.ofInjective (comp_positionEmbedding_injective S hθ k))
          (fieldCoordinates S))))) /
        ((c j).subgroupOf (positionSubgroup S θ k)).index) atTop
      (𝓝 (subseriesWeight S T k)) := by
  have hδf := isDepthFunction_subseriesDepth S T
  by_cases hk : k ∈ T
  · simp only [subseriesWeight, ite_eq_left hk]
    exact tendsto_upper_of_eventually_eq (comp_positionEmbedding_injective S hθ k)
      (fieldCoordinates S) hcomap
      (eventually_chainDepth_eq _ _ (freeChain_antitone S) hδf (subseriesDepth_of_mem S hk))
      (tendsto_solutionDensity S _)
  · simp only [subseriesWeight, ite_eq_right hk]
    exact tendsto_upper_of_tendsto_atTop (comp_positionEmbedding_injective S hθ k)
      (fieldCoordinates S) hcomap
      (tendsto_chainDepth _ _ (freeChain_antitone S) hδf (subseriesDepth_of_notMem S hk))

theorem eventually_levelIndex_le_chainDepth (T : Set ℕ) (k : ℕ) :
    ∀ᶠ j in atTop,
      levelIndex S k ≤ chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k) := by
  have hδf := isDepthFunction_subseriesDepth S T
  by_cases hk : k ∈ T
  · exact (eventually_chainDepth_eq _ _ (freeChain_antitone S) hδf
      (subseriesDepth_of_mem S hk)).mono fun j hj => hj.ge
  · exact (tendsto_chainDepth _ _ (freeChain_antitone S) hδf
      (subseriesDepth_of_notMem S hk)).eventually_ge_atTop _

theorem coordinateSoficEntropy_limitSubshift_eq (T : Set ℕ) {c : ℕ → Subgroup Γ}
    [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
    (hcomap : ∀ k j, (c j).comap (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ k))) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k)))
    (hsep : ∀ k, ∀ g ∉ positionSubgroup S θ k, ∀ᶠ j in atTop, g ∉ positionSubgroup S θ k ⊔ c j)
    {μ : Measure (Γ → ℕ → ZMod S.p)} [IsProbabilityMeasure μ]
    (hμX : μ (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) = 1)
    (hinv : ∀ y ∈ limitSubshift S hθ, μ.map (· + y) = μ) :
    coordinateSoficMeasureEntropy μ c =
        ((∑' k, ENNReal.ofReal (subseriesWeight S T k) : ENNReal) : EReal) ∧
      coordinateSoficTopologicalEntropy (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) c =
        ((∑' k, ENNReal.ofReal (subseriesWeight S T k) : ENNReal) : EReal) := by
  have : ∀ k, Infinite (Γ ⧸ positionSubgroup S θ k) := infinite_quotient_positionSubgroup S hθ
  have hθk := comp_positionEmbedding_injective S hθ
  refine coordinateSoficEntropy_productSubshift_eq (finrank_pos S)
    (L := positionSubgroup S θ) (Y := limitFactor S hθ) ?_
    (fun k => transportWindow S (MonoidHom.ofInjective (hθk k)))
    (fun k => transportPattern S (MonoidHom.ofInjective (hθk k)) (fieldCoordinates S)) ?_ ?_
    (fun j k => lowerApproximant
      (β := fun j => chainDepth (freeChain S) (subseriesDepth S T) j (FreeGroup.of 0 ^ k))
      (hθk k) (fieldCoordinates S) (levelIndex S k) j)
    ?_ ?_ ?_ ?_ ?_ (subseriesWeight S T) (subseriesWeight_nonneg S T) ?_ ?_
  · exact fun k l₀ y hy => shift_mem_limitFactor S hθ k l₀ hy
  · exact fun k => limitFactor_subset_finiteTypeSubshift S hθ k
  · exact hsep
  · exact fun j k l₀ y hy => shift_mem_lowerApproximant (hθk k) (fieldCoordinates S) _ j l₀ hy
  · exact fun j k y hy m hm l => periodic_of_mem_lowerApproximant (hθk k) (fieldCoordinates S)
      (hcomap k) _ j hy m hm l
  · exact fun k F => image_restrict_lowerApproximant_eventually (hθk k) (fieldCoordinates S)
      (eventually_levelIndex_le_chainDepth S T k) F
  · exact hμX
  · exact hinv
  · exact fun k => tendsto_lower_subseries S hθ T (hcomap k)
  · exact fun k => tendsto_upper_subseries S hθ T (hcomap k)

theorem every_value_of_comap [Countable Γ]
    (hchain : ∀ R : ℕ → Subgroup (ExtendedGroup S), IsResidualChain R →
      (∀ j, HasPowerIndex S.p (R j)) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ (∀ j, (c j).comap θ = R j) ∧
          ⨅ j, (θ.range ⊔ c j) = θ.range) :
    ∃ μ : Measure (Γ → ℕ → ZMod S.p),
      IsProbabilityMeasure μ ∧ μ (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) = 1 ∧
      (∀ y ∈ limitSubshift S hθ, μ.map (fun x => x + y) = μ) ∧
      ∀ a : ENNReal, ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧
        coordinateSoficMeasureEntropy μ c = a ∧
        coordinateSoficTopologicalEntropy
          (limitSubshift S hθ : Set (Γ → ℕ → ZMod S.p)) c = a := by
  obtain ⟨μ, hμ, hμX, hinv⟩ := exists_haarMeasure (limitSubshift S hθ)
    (isClosed_limitSubshift S hθ)
  refine ⟨μ, hμ, hμX, hinv, fun a => ?_⟩
  obtain ⟨T, hTa⟩ := exists_levelWeight_subseries S a
  obtain ⟨c, hc, hcp, hcR, hsup⟩ := hchain (depthChain S (subseriesDepth S T))
    (isResidualChain_depthChain S _) (hasPowerIndex_depthChain S _)
  have : ∀ j, (c j).Normal := hc.1
  have : ∀ j, (c j).FiniteIndex := hc.2.1
  have h := coordinateSoficEntropy_limitSubshift_eq S hθ T
    (fun k j => by rw [← Subgroup.comap_comap, hcR j, comap_positionEmbedding_depthChain])
    (fun k g hg => eventually_notMem_sup_of_comap S hc.2.2.1 hcR hsup _
      (fun d hd => eventually_notMem_sup_depthChain S _ _ hd) hg) hμX hinv
  rw [tsum_subseriesWeight, hTa] at h
  exact ⟨c, hc, hcp, h.1, h.2⟩

end B0175

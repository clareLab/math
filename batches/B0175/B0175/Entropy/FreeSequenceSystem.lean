module

public import B0175.Entropy.SequenceSystem
public import B0175.Entropy.FreeGroupValues

@[expose] public section

namespace B0175

open B0080

open Filter Topology MeasureTheory Lueck

section Comap

variable {D Γ : Type*} [Group D] [Group Γ] {θ : Γ →* D}

theorem isResidualChain_comap_of_injective (hθ : Function.Injective θ) {R : ℕ → Subgroup D}
    (hR : IsResidualChain R) : IsResidualChain fun j => (R j).comap θ := by
  refine ⟨fun j => (hR.1 j).comap θ, fun j => ?_,
    fun i j hij => Subgroup.comap_mono (hR.2.2.1 hij), ?_⟩
  · have := hR.2.1 j
    infer_instance
  · rw [← Subgroup.comap_iInf, hR.2.2.2, MonoidHom.comap_bot]
    exact (MonoidHom.ker_eq_bot_iff θ).2 hθ

theorem hasPowerIndex_comap {p : ℕ} [Fact p.Prime] {N : Subgroup D} [N.Normal]
    (h : HasPowerIndex p N) : HasPowerIndex p (N.comap θ) := by
  obtain ⟨e, he⟩ := h
  have hd := N.relIndex_dvd_index_of_normal θ.range
  rw [he] at hd
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 hd
  exact ⟨m, by rw [Subgroup.index_comap, hm]⟩

theorem eventually_notMem_sup_comap {c : ℕ → Subgroup D} {H : Subgroup Γ} {K : Subgroup D}
    (hHK : H.map θ ≤ K) (hKH : ∀ g, θ g ∈ K → g ∈ H)
    (hK : ∀ d ∉ K, ∀ᶠ j in atTop, d ∉ K ⊔ c j) {g : Γ} (hg : g ∉ H) :
    ∀ᶠ j in atTop, g ∉ H ⊔ (c j).comap θ := by
  filter_upwards [hK (θ g) fun h => hg (hKH g h)] with j hj hmem
  apply hj
  have h2 := Subgroup.mem_map_of_mem θ hmem
  rw [Subgroup.map_sup] at h2
  exact sup_le_sup hHK (Subgroup.map_comap_le _ _) h2

noncomputable def restrictAutomorphism (hθ : Function.Injective θ) (τ : MulAut D)
    (hτ : θ.range.map τ.toMonoidHom = θ.range) : MulAut Γ :=
  (MonoidHom.ofInjective hθ).trans (((τ.subgroupMap θ.range).trans
    (MulEquiv.subgroupCongr hτ)).trans (MonoidHom.ofInjective hθ).symm)

theorem apply_restrictAutomorphism (hθ : Function.Injective θ) (τ : MulAut D)
    (hτ : θ.range.map τ.toMonoidHom = θ.range) (g : Γ) :
    θ (restrictAutomorphism hθ τ hτ g) = τ (θ g) := by
  have e := congrArg Subtype.val ((MonoidHom.ofInjective hθ).apply_symm_apply
    (((τ.subgroupMap θ.range).trans (MulEquiv.subgroupCongr hτ)) (MonoidHom.ofInjective hθ g)))
  rw [MonoidHom.ofInjective_apply] at e
  exact e

end Comap

section Free

variable (S : Lueck.Setting) {Γ : Type*} [Group Γ] {θ : Γ →* ExtendedGroup S}
  (hθ : Function.Injective θ) (hpos : ∀ s, ∀ h ∈ S.H, positionEmbedding S s h ∈ θ.range)
  (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)

variable (θ) in
noncomputable abbrev freeMarkerSubgroup : Subgroup Γ := (cyclicPreimage S).comap θ

variable (θ) in
noncomputable def freeMarkerPhase : freeMarkerSubgroup S θ →* Multiplicative ℤ :=
  (phaseHom S).comp (θ.comp (freeMarkerSubgroup S θ).subtype)

theorem freeMarkerPhase_apply (m : freeMarkerSubgroup S θ) :
    freeMarkerPhase S θ m = phaseHom S (θ m) := rfl

include hE in
theorem exists_freeMarkerGenerator :
    ∃ g : freeMarkerSubgroup S θ, θ g = Monoid.Coprod.inr (FreeGroup.of 0) := by
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.1 (hE (FreeGroup.of 0))
  refine ⟨⟨g, ?_⟩, hg⟩
  show θ g ∈ cyclicPreimage S
  rw [hg]
  exact inr_mem_cyclicPreimage S

include hpos in
theorem exists_freeMarkerOrderElement :
    ∃ g : freeMarkerSubgroup S θ, θ g = baseInclusion S (freeEmbedding S (FreeGroup.of 0)) := by
  obtain ⟨g, hg⟩ := MonoidHom.mem_range.1
    (hpos 1 (freeEmbedding S (FreeGroup.of 0)) (freeEmbedding_mem_H S _))
  rw [positionEmbedding_one] at hg
  refine ⟨⟨g, ?_⟩, hg⟩
  show θ g ∈ cyclicPreimage S
  rw [hg]
  exact baseInclusion_mem_cyclicPreimage S _

noncomputable abbrev freeSequencePosition (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) :
    Subgroup Γ :=
  freePosition hθ hpos (positionExponent S s i κ)

noncomputable abbrev freeSequenceFactor (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) :
    AddSubgroup (freeSequencePosition S hθ hpos s i κ → Fin (transversalRank S) → ZMod S.p) :=
  recodedLimitFactor (positionLift_injective hθ hpos (positionExponent S s i κ))
    (transversalCoordinates S) 0

theorem freeSequencePosition_le (s : ℕ) (i : Fin s) (κ : MarkerClass S.p) :
    freeSequencePosition S hθ hpos s i κ ≤ freeMarkerSubgroup S θ := by
  rintro _ ⟨h, rfl⟩
  show θ (positionLift hθ hpos _ h) ∈ cyclicPreimage S
  rw [apply_positionLift]
  exact positionEmbedding_mem_cyclicPreimage S _ _

theorem freeMarkerPhase_eq_one_of_mem (s : ℕ) (i : Fin s) (κ : MarkerClass S.p)
    (m : freeMarkerSubgroup S θ) (hm : (m : Γ) ∈ freeSequencePosition S hθ hpos s i κ) :
    freeMarkerPhase S θ m = 1 := by
  obtain ⟨h, hh⟩ := hm
  rw [freeMarkerPhase_apply, ← hh, apply_positionLift, phaseHom_positionEmbedding]

include hE in
theorem infinite_quotient_freeMarkerSubgroup : Infinite (Γ ⧸ freeMarkerSubgroup S θ) := by
  choose z hz using fun l : ℕ => MonoidHom.mem_range.1 (hE (FreeGroup.of (1 : Fin 2) ^ (l : ℤ)))
  refine Infinite.of_injective (fun l : ℕ => ((z l : Γ) : Γ ⧸ freeMarkerSubgroup S θ))
    fun k l h => ?_
  rw [QuotientGroup.eq] at h
  have h1 : Monoid.Coprod.snd (θ ((z k)⁻¹ * z l)) ∈
      Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) := h
  rw [map_mul, map_inv, hz, hz, map_mul, map_inv, Monoid.Coprod.snd_apply_inr,
    Monoid.Coprod.snd_apply_inr] at h1
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 h1
  have h2 := congrArg (fun g => Multiplicative.toAdd (letterExponent 1 g)) ha
  simp [letterExponent] at h2
  omega

include hθ in
theorem freePosition_mem_of_apply_mem (hH : ∀ g, baseProjection S (θ g) ∈ S.H) (k : ℕ) (g : Γ)
    (hg : θ g ∈ (positionEmbedding S (FreeGroup.of 0 ^ k)).range) :
    g ∈ freePosition hθ hpos k := by
  obtain ⟨a, ha⟩ := hg
  have hb : baseProjection S (positionEmbedding S (FreeGroup.of 0 ^ k) a) = a :=
    DFunLike.congr_fun (baseProjection_comp_positionEmbedding S _) a
  have haH : a ∈ S.H := by
    rw [← hb, ha]
    exact hH g
  refine ⟨⟨a, haH⟩, hθ ?_⟩
  rw [apply_positionLift, ← ha]

theorem map_freePosition_le (k : ℕ) :
    (freePosition hθ hpos k).map θ ≤ (positionEmbedding S (FreeGroup.of 0 ^ k)).range := by
  rintro _ ⟨x, ⟨h, rfl⟩, rfl⟩
  exact ⟨h, (apply_positionLift hθ hpos k h).symm⟩

noncomputable def freeSequenceWeight : ℝ := Real.log S.q * solutionDensity S 0

theorem freeSequenceWeight_pos : 0 < freeSequenceWeight S :=
  mul_pos (log_q_pos S)
    (lt_of_lt_of_le (div_pos one_pos (index_K_pos S 0)) (inv_index_le_solutionDensity S 0))

open Classical in
theorem tendsto_free_sequence_limits (T : ℕ → Set ℕ) (n b : ℕ) {c : ℕ → Subgroup Γ}
    [∀ j, (c j).Normal]
    (hcomap : ∀ j, (c j).comap (positionLift hθ hpos (S.p ^ n)) =
      (S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b))).subgroupOf S.H) :
    Tendsto (fun j => Real.log (Nat.card (recodedLowerApproximant
      (β := fun j => chainDepth (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b))
      (positionLift_injective hθ hpos (S.p ^ n)) (transversalCoordinates S) 0 j)) /
        ((c j).subgroupOf (freePosition hθ hpos (S.p ^ n))).index) atTop
      (𝓝 (if n ∈ T b then freeSequenceWeight S else 0)) ∧
    Tendsto (fun j => Real.log (Nat.card (periodicPoints (freePosition hθ hpos (S.p ^ n)) (c j)
      (finiteTypeSubshift (freePosition hθ hpos (S.p ^ n))
        (recodedGridWindow (positionLift_injective hθ hpos (S.p ^ n)))
        (recodedGridPattern (positionLift_injective hθ hpos (S.p ^ n))
          (transversalCoordinates S))))) /
        ((c j).subgroupOf (freePosition hθ hpos (S.p ^ n))).index) atTop
      (𝓝 (if n ∈ T b then freeSequenceWeight S else 0)) := by
  have hp : 2 ≤ S.p := S.prime.out.two_le
  have hφ := positionLift_injective hθ hpos (S.p ^ n)
  by_cases hn : n ∈ T b
  · rw [ite_eq_left hn]
    have hβ : ∀ᶠ j in atTop, chainDepth (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b) = 0 := by
      refine Eventually.of_forall fun j => ?_
      have h := chainDepth_le (freeChain S) (sequenceDepth S.p T) j
        (FreeGroup.of 0 ^ S.p ^ n * FreeGroup.of 1 ^ S.p ^ b)
      rw [sequenceDepth_of_mem hp hn, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h
      exact h
    exact ⟨tendsto_lower_recoded_of_eventually_eq hφ (transversalCoordinates S) hcomap hβ
      (tendsto_solutionDensity S 0),
      tendsto_upper_recoded_of_eventually_eq hφ (transversalCoordinates S) hcomap hβ
        (tendsto_solutionDensity S 0)⟩
  · rw [ite_eq_right hn]
    have hβ := tendsto_chainDepth (freeChain S) (sequenceDepth S.p T) (freeChain_antitone S)
      (isDepthFunction_sequenceDepth S T) (sequenceDepth_of_notMem hp hn)
    exact ⟨tendsto_lower_recoded_of_tendsto_atTop hφ (transversalCoordinates S) hcomap 0 hβ,
      tendsto_upper_recoded_of_tendsto_atTop hφ (transversalCoordinates S) hcomap hβ⟩

theorem finite_recodedLowerApproximant_zero (n : ℕ) (β : ℕ → ℕ) (j : ℕ) :
    Finite (recodedLowerApproximant (β := β) (positionLift_injective hθ hpos n)
      (transversalCoordinates S) 0 j) := by
  refine Nat.finite_of_card_ne_zero ?_
  unfold recodedLowerApproximant
  rw [ite_eq_left (Nat.zero_le _), natCard_transport_eq, natCard_recodedSubgroup]
  exact (natCard_fixedGridPolynomials_pos (S.N (j + 2) ⊓ S.K 0)).ne'

end Free

end B0175

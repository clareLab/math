module

public import B0175.Entropy.FreeSequenceSystem
public import B0175.Entropy.AlphabetChange

@[expose] public section

namespace B0175

open B0080

open Filter Topology MeasureTheory Lueck

variable (S : Lueck.Setting) {Γ : Type*} [Group Γ] {θ : Γ →* ExtendedGroup S}
  (hθ : Function.Injective θ) (hpos : ∀ s, ∀ h ∈ S.H, positionEmbedding S s h ∈ θ.range)
  (hE : ∀ e, (Monoid.Coprod.inr e : ExtendedGroup S) ∈ θ.range)

abbrev FreeSequenceAlphabet (s : ℕ) : Type :=
  Fin (S.p ^ 2) × (Fin s → Fin (transversalRank S) → ZMod S.p)

include hθ hpos hE in
theorem free_entropy_sequence [Countable Γ] (τ : MulAut Γ) (hτ : ∀ g, θ (τ g) = twist S (θ g))
    (hH : ∀ g, baseProjection S (θ g) ∈ S.H) (L : ℝ) :
    ∃ s : ℕ, ∃ X : Set (Γ → FreeSequenceAlphabet S s),
    ∃ μ : Measure (Γ → FreeSequenceAlphabet S s),
      IsClosed X ∧ (∀ g : Γ, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧ IsProbabilityMeasure μ ∧
      μ X = 1 ∧ (∀ g : Γ, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧
      ∀ a : ℕ → ℝ, (∀ b, 0 ≤ a b ∧ a b ≤ L) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ ∀ b : ℕ,
          soficMeasureEntropy μ (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))) =
            a b ∧
          soficTopologicalEntropy X
            (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))) = a b := by
  classical
  have hwpos : 0 < freeSequenceWeight S := freeSequenceWeight_pos S
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈L / freeSequenceWeight S⌉₊ := ⟨_, rfl⟩
  have hYc : ∀ i κ, IsClosed (freeSequenceFactor S hθ hpos s i κ :
      Set (freeSequencePosition S hθ hpos s i κ → Fin (transversalRank S) → ZMod S.p)) :=
    fun i κ => isClosed_recodedLimitFactor _ _ _
  obtain ⟨σ₀, hσ₀⟩ := exists_freeMarkerGenerator S hE
  obtain ⟨c₀, hc₀⟩ := exists_freeMarkerOrderElement S hpos
  obtain ⟨hprob, hX, hinv⟩ := markerMeasure_spec (freeMarkerPhase S θ)
    (freeSequencePosition S hθ hpos s) (freeSequenceFactor S hθ hpos s)
    (freeSequencePosition_le S hθ hpos s) (freeMarkerPhase_eq_one_of_mem S hθ hpos s) hYc
  refine ⟨s, markerSystem (freeMarkerPhase S θ) (freeSequencePosition S hθ hpos s)
      (freeSequenceFactor S hθ hpos s),
    markerMeasure (freeMarkerPhase S θ) (freeSequencePosition S hθ hpos s)
      (freeSequenceFactor S hθ hpos s) hYc,
    isClosed_markerSystem _ _ _ hYc, fun g x hx => shift_mem_markerSystem _ _ _ hx g, hprob, hX,
    hinv, fun a ha => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Fin s → ℝ,
      x = fun b (i : Fin s) => clippedPart (a b / freeSequenceWeight S) i := ⟨_, rfl⟩
  obtain ⟨R, hR, hRp, hRc, -, hsnd, hmem⟩ :=
    exists_depthChain S (sequenceDepth S.p (digitSet S s x))
  have hres0 := isResidualChain_sequenceChain S hR
  refine ⟨fun j => (sequenceChain S R j).comap θ, isResidualChain_comap_of_injective hθ hres0,
    fun j => ?_, fun b => ?_⟩
  · have := hres0.1 j
    exact hasPowerIndex_comap (hasPowerIndex_sequenceChain S hR.1 hRp j)
  have hres := isResidualChain_comap_mulEquiv
    (isResidualChain_comap_of_injective hθ hres0) (τ ^ S.p ^ b)
  have hcn : ∀ j, (((sequenceChain S R j).comap θ).comap
      (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).Normal := hres.1
  have hcf : ∀ j, (((sequenceChain S R j).comap θ).comap
      (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).FiniteIndex := hres.2.1
  have hτm : ∀ g, (twist S ^ S.p ^ b) (θ g) = θ ((τ ^ S.p ^ b) g) :=
    pow_apply_of_comm (fun g => (hτ g).symm) (S.p ^ b)
  have hcθ : ∀ j, ((sequenceChain S R j).comap θ).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) =
      (twistedChain S R (S.p ^ b) j).comap θ := by
    intro j
    ext g
    show θ ((τ ^ S.p ^ b) g) ∈ sequenceChain S R j ↔
      (twist S ^ S.p ^ b) (θ g) ∈ sequenceChain S R j
    rw [hτm]
  have hcomap : ∀ i κ j, (((sequenceChain S R j).comap θ).comap
      (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).comap
        (positionLift hθ hpos (positionExponent S s i κ)) =
      (S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (sequenceDepth S.p (digitSet S s x)) j
        (FreeGroup.of 0 ^ positionExponent S s i κ * FreeGroup.of 1 ^ S.p ^ b))).subgroupOf
          S.H := by
    intro i κ j
    rw [hcθ j, Subgroup.comap_comap, comp_positionLift, ← Subgroup.comap_comap,
      comap_positionEmbedding_twistedChain hRc]
    rfl
  have hlim := fun i κ => tendsto_free_sequence_limits S hθ hpos (digitSet S s x)
    (positionNumber S s (i, κ)) b (hcomap i κ)
  have := infinite_quotient_freeMarkerSubgroup S hE
  have hord : Tendsto (fun j => ((((sequenceChain S R j).comap θ).comap
      (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).subgroupOf
        (Subgroup.zpowers (c₀ : Γ))).index) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_pow_notMem_twistedChain hRc (S.p ^ b) k] with j hj
    refine le_index_subgroupOf_zpowers fun n hn hm => hj n hn ?_
    rw [hcθ j, Subgroup.mem_comap, map_pow, hc₀] at hm
    exact hm
  have hψc : ∀ j (m : freeMarkerSubgroup S θ),
      (m : Γ) ∈ ((sequenceChain S R j).comap θ).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) →
        psiResidue (p := S.p) (freeMarkerPhase S θ) j m = 0 := by
    intro j m hm
    rw [hcθ j, Subgroup.mem_comap] at hm
    have h1 := mem_phaseKernel_of_mem_twistedChain hm
    rw [mem_phaseKernel] at h1
    rw [psiResidue, freeMarkerPhase_apply]
    exact h1
  have hsepM : ∀ g ∉ freeMarkerSubgroup S θ, ∀ᶠ j in atTop, g ∉ freeMarkerSubgroup S θ ⊔
      ((sequenceChain S R j).comap θ).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) := by
    intro g hg
    simp only [hcθ]
    exact eventually_notMem_sup_comap (Subgroup.map_comap_le _ _) (fun g h => h)
      (fun d hd => eventually_notMem_cyclicPreimage_sup hR hsnd (S.p ^ b) hd) hg
  have hsep : ∀ i κ, ∀ g ∉ freeSequencePosition S hθ hpos s i κ, ∀ᶠ j in atTop,
      g ∉ freeSequencePosition S hθ hpos s i κ ⊔
        ((sequenceChain S R j).comap θ).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) := by
    intro i κ g hg
    simp only [hcθ]
    exact eventually_notMem_sup_comap (map_freePosition_le S hθ hpos _)
      (freePosition_mem_of_apply_mem S hθ hpos hH _)
      (fun d hd => eventually_notMem_positionEmbedding_sup hR hmem (S.p ^ b) _ hd) hg
  obtain ⟨γ, hγdef⟩ : ∃ γ : Fin s → MarkerClass S.p → ℝ,
      γ = fun (i : Fin s) (κ : MarkerClass S.p) =>
      if (κ : ℕ × ℕ).2 ≤ digit (S.p ^ 2) (clippedPart (a b / freeSequenceWeight S) i)
        (κ : ℕ × ℕ).1 then freeSequenceWeight S else 0 := ⟨_, rfl⟩
  have hγ : ∀ i κ, (if positionNumber S s (i, κ) ∈ digitSet S s x b then
      freeSequenceWeight S else 0) = γ i κ := by
    intro i κ
    rw [hγdef]
    refine if_congr ?_ rfl rfl
    rw [positionNumber_mem_digitSet_iff, hx]
  have hy0 : 0 ≤ a b / freeSequenceWeight S := div_nonneg (ha b).1 hwpos.le
  have hys : a b / freeSequenceWeight S ≤ s := by
    rw [hs]
    exact (div_le_div_of_nonneg_right (ha b).2 hwpos.le).trans (Nat.le_ceil _)
  have hsum := tendsto_sum_partDigits (p := S.p) (freeSequenceWeight S)
    (a b / freeSequenceWeight S) s hy0 hys
  have e : freeSequenceWeight S * (a b / freeSequenceWeight S) = a b := by
    field_simp
  rw [e] at hsum
  have hsum' : Tendsto (fun J => ∑ i, ∑ κ ∈ classesBelow (p := S.p) J,
      γ i κ / ((S.p : ℝ) ^ 2) ^ (κ.1.1 + 1)) atTop (𝓝 (a b)) := by
    rw [hγdef]
    exact hsum
  exact soficEntropy_markerSystem_eq (p := S.p) (ψ := freeMarkerPhase S θ)
    (L := freeSequencePosition S hθ hpos s) (Y := freeSequenceFactor S hθ hpos s)
    (hL := freeSequencePosition_le S hθ hpos s)
    (hψ := freeMarkerPhase_eq_one_of_mem S hθ hpos s) (hYc := hYc)
    (hY := fun i κ l₀ y hy => shift_mem_recodedLimitFactor _ _ 0 l₀ hy)
    (hYZ := fun i κ => recodedLimitFactor_subset_finiteTypeSubshift _ _ 0)
    (σ := σ₀) (c₀ := c₀)
    (hσ := by rw [freeMarkerPhase_apply, hσ₀, phaseHom_inr_of_zero])
    (hc₀ := by rw [freeMarkerPhase_apply, hc₀, ← positionEmbedding_one,
      phaseHom_positionEmbedding])
    (c := fun j => ((sequenceChain S R j).comap θ).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)))
    (hord := hord) (hψc := hψc) (hsepM := hsepM) (hsep := hsep)
    (C := fun j i κ => recodedLowerApproximant (β := fun j => chainDepth (freeChain S)
      (sequenceDepth S.p (digitSet S s x)) j
        (FreeGroup.of 0 ^ positionExponent S s i κ * FreeGroup.of 1 ^ S.p ^ b))
      (positionLift_injective hθ hpos (positionExponent S s i κ)) (transversalCoordinates S) 0 j)
    (hCinv := fun j i κ l₀ y hy => shift_mem_recodedLowerApproximant _ _ 0 j l₀ hy)
    (hCper := fun j i κ y hy m hm l =>
      periodic_of_mem_recodedLowerApproximant _ _ (hcomap i κ) 0 j hy m hm l)
    (hpat := fun i κ F => image_restrict_recodedLowerApproximant_eventually _ _
      (Eventually.of_forall fun _ => Nat.zero_le _) F)
    (hCfin := fun j i κ => finite_recodedLowerApproximant_zero S hθ hpos _ _ j)
    (γ := γ) (hlow := fun i κ => by rw [← hγ i κ]; exact (hlim i κ).1)
    (hup := fun i κ => by rw [← hγ i κ]; exact (hlim i κ).2) (s := a b) (hs := hsum')

theorem freeSchreierMap_mem_range_iff (d : ExtendedGroup S) :
    d ∈ (freeSchreierMap S).range ↔ baseProjection S d ∈ S.H := by
  constructor
  · rintro ⟨g, rfl⟩
    exact baseProjection_freeSchreierMap_mem S g
  · intro h
    have e : d = d * (baseInclusion S (baseProjection S d))⁻¹ *
        baseInclusion S (baseProjection S d) := by group
    rw [e]
    exact mem_range_freeSchreierMap S (mul_mem (mul_inv_baseProjection_mem S d)
      (baseInclusion_mem_range_schreierMap S h))

theorem baseProjection_twistHom (r : FreeGroup (Fin 2)) (d : ExtendedGroup S) :
    baseProjection S (twistHom S r d) = baseProjection S d := by
  induction d using Monoid.Coprod.induction_on with
  | inl b =>
    have h := DFunLike.congr_fun (twistHom_comp_baseInclusion S r) ((toBaseGroup S).symm b)
    have h2 := DFunLike.congr_fun (baseProjection_comp_positionEmbedding S r)
      ((toBaseGroup S).symm b)
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h h2
    have e : (Monoid.Coprod.inl b : ExtendedGroup S) =
        baseInclusion S ((toBaseGroup S).symm b) := rfl
    rw [e, h, h2, baseProjection_baseInclusion]
  | inr e => simp [twistHom]
  | mul x y hx hy => simp only [map_mul, hx, hy]

theorem map_range_freeSchreierMap_twist :
    (freeSchreierMap S).range.map (twist S).toMonoidHom = (freeSchreierMap S).range := by
  ext d
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, freeSchreierMap_mem_range_iff] at hx
    rw [freeSchreierMap_mem_range_iff]
    rw [MulEquiv.coe_toMonoidHom, twist_apply, baseProjection_twistHom]
    exact hx
  · intro hd
    refine ⟨(twist S).symm d, ?_, MulEquiv.apply_symm_apply _ d⟩
    rw [freeSchreierMap_mem_range_iff] at hd
    rw [SetLike.mem_coe, freeSchreierMap_mem_range_iff]
    show baseProjection S (twistHom S (FreeGroup.of 1)⁻¹ d) ∈ S.H
    rw [baseProjection_twistHom]
    exact hd

noncomputable def freeTwist : MulAut (FreeGroup (Fin (schreierRank S))) :=
  restrictAutomorphism (freeSchreierMap_injective S) (twist S) (map_range_freeSchreierMap_twist S)

theorem freeSchreierMap_freeTwist (g : FreeGroup (Fin (schreierRank S))) :
    freeSchreierMap S (freeTwist S g) = twist S (freeSchreierMap S g) :=
  apply_restrictAutomorphism _ _ _ g

theorem entropy_sequence_along_automorphism_free_group (p : ℕ) (hp : p.Prime) :
    ∃ r : ℕ, RealizesEntropySequences p (FreeGroup (Fin r)) := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨schreierRank (Lueck.Setting.ofPrime p), freeTwist (Lueck.Setting.ofPrime p),
    fun L _ => ?_⟩
  obtain ⟨s, X, μ, hXc, hXs, hμ, hμX, hμs, hval⟩ := free_entropy_sequence
    (Lueck.Setting.ofPrime p) (freeSchreierMap_injective _)
    (fun s h hh => positionEmbedding_mem_range_freeSchreierMap _ s h hh)
    (inr_mem_range_freeSchreierMap _) (freeTwist _) (freeSchreierMap_freeTwist _)
    (baseProjection_freeSchreierMap_mem _) L
  have e := Finite.equivFin (FreeSequenceAlphabet (Lueck.Setting.ofPrime p) s)
  refine ⟨
    Nat.card (FreeSequenceAlphabet (Lueck.Setting.ofPrime p) s), relabel e '' X,
    μ.map (relabel e), isClosed_relabel_image e hXc,
    fun g x hx => shift_mem_relabel_image e hXs g hx,
    (Measure.isProbabilityMeasure_map_iff (measurable_relabel e).aemeasurable).mpr hμ,
    map_relabel_image e μ hμX, map_relabel_shift e μ hμs, fun a ha => ?_⟩
  obtain ⟨c, hc, hcp, hcb⟩ := hval a ha
  refine ⟨c, hc, hcp, fun b => ?_⟩
  rw [soficMeasureEntropy_relabel, soficTopologicalEntropy_relabel]
  exact hcb b

end B0175

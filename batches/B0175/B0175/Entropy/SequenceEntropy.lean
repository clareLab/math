module

public import B0175.Entropy.SequenceSystem

@[expose] public section

namespace B0175

open B0080

open Filter Topology MeasureTheory Lueck

variable (S : Lueck.Setting) {Γ : Type*} [Group Γ] {θ : ExtendedGroup S →* Γ}
  (hθ : Function.Injective θ)

abbrev SequenceAlphabet (s : ℕ) : Type :=
  Fin (S.p ^ 2) × (Fin s → Fin (Module.finrank (ZMod S.p) S.F) → ZMod S.p)

include hθ in
theorem entropy_sequence_of_embedding [Countable Γ] (τ : MulAut Γ)
    (hτ : ∀ d, τ (θ d) = θ (twist S d))
    (hchain : ∀ R : ℕ → Subgroup (ExtendedGroup S), IsResidualChain R →
      (∀ j, HasPowerIndex S.p (R j)) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ (∀ j, (c j).comap θ = R j) ∧
          ⨅ j, (θ.range ⊔ c j) = θ.range)
    (L : ℝ) :
    ∃ s : ℕ, ∃ X : Set (Γ → SequenceAlphabet S s), ∃ μ : Measure (Γ → SequenceAlphabet S s),
      IsClosed X ∧ (∀ g : Γ, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X) ∧ IsProbabilityMeasure μ ∧
      μ X = 1 ∧ (∀ g : Γ, μ.map (fun x h => x (g⁻¹ * h)) = μ) ∧
      ∀ a : ℕ → ℝ, (∀ b, 0 ≤ a b ∧ a b ≤ L) → ∃ c : ℕ → Subgroup Γ, IsResidualChain c ∧
        (∀ j, HasPowerIndex S.p (c j)) ∧ ∀ b : ℕ,
          soficMeasureEntropy μ (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))) =
            a b ∧
          soficTopologicalEntropy X
            (fun j => (c j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))) = a b := by
  classical
  have hwpos : 0 < sequenceWeight S := sequenceWeight_pos S
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈L / sequenceWeight S⌉₊ := ⟨_, rfl⟩
  have hYc := isClosed_sequenceFactor S hθ s
  obtain ⟨hprob, hX, hinv⟩ := markerMeasure_spec (markerPhase S hθ) (sequencePosition S θ s)
    (sequenceFactor S hθ s) (sequencePosition_le S s) (markerPhase_eq_one_of_mem S hθ s) hYc
  refine ⟨s, markerSystem (markerPhase S hθ) (sequencePosition S θ s) (sequenceFactor S hθ s),
    markerMeasure (markerPhase S hθ) (sequencePosition S θ s) (sequenceFactor S hθ s) hYc,
    isClosed_markerSystem _ _ _ hYc, fun g x hx => shift_mem_markerSystem _ _ _ hx g, hprob, hX,
    hinv, fun a ha => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Fin s → ℝ,
      x = fun b (i : Fin s) => clippedPart (a b / sequenceWeight S) i :=
    ⟨_, rfl⟩
  obtain ⟨R, hR, hRp, hRc, -, hsnd, hmem⟩ :=
    exists_depthChain S (sequenceDepth S.p (digitSet S s x))
  obtain ⟨G, hG, hGp, hGc, hGsup⟩ := hchain (sequenceChain S R)
    (isResidualChain_sequenceChain S hR) (hasPowerIndex_sequenceChain S hR.1 hRp)
  refine ⟨G, hG, hGp, fun b => ?_⟩
  have hGn : ∀ j, (G j).Normal := hG.1
  have hres := isResidualChain_comap_mulEquiv hG (τ ^ S.p ^ b)
  have hcn : ∀ j, ((G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).Normal := hres.1
  have hcf : ∀ j, ((G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).FiniteIndex := hres.2.1
  have hτm := pow_apply_of_comm hτ (S.p ^ b)
  have hcθ : ∀ j, ((G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).comap θ =
      twistedChain S R (S.p ^ b) j := by
    intro j
    ext d
    show (τ ^ S.p ^ b) (θ d) ∈ G j ↔ (twist S ^ S.p ^ b) d ∈ sequenceChain S R j
    rw [hτm, ← hGc j]
    rfl
  have hcomap : ∀ i κ j, ((G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).comap
      (θ.comp (positionEmbedding S (FreeGroup.of 0 ^ positionExponent S s i κ))) =
      S.N (j + 2) ⊓ S.K (chainDepth (freeChain S) (sequenceDepth S.p (digitSet S s x)) j
        (FreeGroup.of 0 ^ positionExponent S s i κ * FreeGroup.of 1 ^ S.p ^ b)) := by
    intro i κ j
    rw [← Subgroup.comap_comap, hcθ j, comap_positionEmbedding_twistedChain hRc]
  have hlim := fun i κ => tendsto_sequence_limits S hθ (digitSet S s x)
    (positionNumber S s (i, κ)) b (hcomap i κ)
  have hθsep : ∀ g ∉ θ.range, ∀ᶠ j in atTop,
      g ∉ θ.range ⊔ (G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) :=
    fun g hg => eventually_notMem_range_sup_comap hG.2.2.1 hGsup (τ ^ S.p ^ b)
      (twist S ^ S.p ^ b) hτm hg
  have := infinite_quotient_map hθ (cyclicPreimage S)
  have hord : Tendsto (fun j => (((G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b))).subgroupOf
      (Subgroup.zpowers ((markerOrderElement S : markerSubgroup S θ) : Γ))).index)
        atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_pow_notMem_twistedChain hRc (S.p ^ b) k] with j hj
    refine le_index_subgroupOf_zpowers fun n hn hm => hj n hn ?_
    rw [← hcθ j, Subgroup.mem_comap, map_pow]
    exact hm
  have hψc : ∀ j (m : markerSubgroup S θ),
      (m : Γ) ∈ (G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) →
        psiResidue (p := S.p) (markerPhase S hθ) j m = 0 := by
    intro j m hm
    obtain ⟨d, -, e, hψd⟩ := exists_markerPhase S hθ m
    have hdc : d ∈ twistedChain S R (S.p ^ b) j := by
      rw [← hcθ j, Subgroup.mem_comap, e]
      exact hm
    have h1 := mem_phaseKernel_of_mem_twistedChain hdc
    rw [mem_phaseKernel] at h1
    rw [psiResidue, hψd]
    exact h1
  have hsepM : ∀ g ∉ markerSubgroup S θ, ∀ᶠ j in atTop,
      g ∉ markerSubgroup S θ ⊔ (G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) :=
    fun g hg => eventually_notMem_map_sup hθsep (fun d hd =>
      (eventually_notMem_cyclicPreimage_sup hR hsnd (S.p ^ b) hd).mono fun j hj => by
        rwa [hcθ j]) hg
  have hsep : ∀ i κ, ∀ g ∉ sequencePosition S θ s i κ, ∀ᶠ j in atTop,
      g ∉ sequencePosition S θ s i κ ⊔ (G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)) := by
    intro i κ g hg
    simp only [sequencePosition, positionSubgroup, MonoidHom.range_comp] at hg ⊢
    exact eventually_notMem_map_sup hθsep (fun d hd =>
      (eventually_notMem_positionEmbedding_sup hR hmem (S.p ^ b) _ hd).mono fun j hj => by
        rwa [hcθ j]) hg
  obtain ⟨γ, hγdef⟩ : ∃ γ : Fin s → MarkerClass S.p → ℝ,
      γ = fun (i : Fin s) (κ : MarkerClass S.p) =>
      if (κ : ℕ × ℕ).2 ≤ digit (S.p ^ 2) (clippedPart (a b / sequenceWeight S) i)
        (κ : ℕ × ℕ).1 then sequenceWeight S else 0 := ⟨_, rfl⟩
  have hγ : ∀ i κ, (if positionNumber S s (i, κ) ∈ digitSet S s x b then sequenceWeight S
      else 0) = γ i κ := by
    intro i κ
    rw [hγdef]
    refine if_congr ?_ rfl rfl
    rw [positionNumber_mem_digitSet_iff, hx]
  have hy0 : 0 ≤ a b / sequenceWeight S := div_nonneg (ha b).1 hwpos.le
  have hys : a b / sequenceWeight S ≤ s := by
    rw [hs]
    exact (div_le_div_of_nonneg_right (ha b).2 hwpos.le).trans (Nat.le_ceil _)
  have hsum := tendsto_sum_partDigits (p := S.p) (sequenceWeight S) (a b / sequenceWeight S) s
    hy0 hys
  have e : sequenceWeight S * (a b / sequenceWeight S) = a b := by
    field_simp
  rw [e] at hsum
  have hsum' : Tendsto (fun J => ∑ i, ∑ κ ∈ classesBelow (p := S.p) J,
      γ i κ / ((S.p : ℝ) ^ 2) ^ (κ.1.1 + 1)) atTop (𝓝 (a b)) := by
    rw [hγdef]
    exact hsum
  exact soficEntropy_markerSystem_eq (p := S.p) (ψ := markerPhase S hθ)
    (L := sequencePosition S θ s) (Y := sequenceFactor S hθ s)
    (hL := sequencePosition_le S s) (hψ := markerPhase_eq_one_of_mem S hθ s) (hYc := hYc)
    (hY := fun i κ l₀ y hy => shift_mem_sequenceFactor S hθ s i κ l₀ hy)
    (hYZ := fun i κ => sequenceFactor_subset_finiteTypeSubshift S hθ s i κ)
    (σ := markerGenerator S) (c₀ := markerOrderElement S)
    (hσ := markerPhase_markerGenerator S hθ) (hc₀ := markerPhase_markerOrderElement S hθ)
    (c := fun j => (G j).comap (MulEquiv.toMonoidHom (τ ^ S.p ^ b)))
    (hord := hord) (hψc := hψc) (hsepM := hsepM) (hsep := hsep)
    (C := fun j i κ => lowerApproximant (β := fun j => chainDepth (freeChain S)
      (sequenceDepth S.p (digitSet S s x)) j
        (FreeGroup.of 0 ^ positionExponent S s i κ * FreeGroup.of 1 ^ S.p ^ b))
      (comp_positionEmbedding_injective S hθ (positionExponent S s i κ)) (fieldCoordinates S) 0 j)
    (hCinv := fun j i κ l₀ y hy => shift_mem_lowerApproximant _ _ 0 j l₀ hy)
    (hCper := fun j i κ y hy m hm l =>
      periodic_of_mem_lowerApproximant _ _ (hcomap i κ) 0 j hy m hm l)
    (hpat := fun i κ F => image_restrict_lowerApproximant_eventually _ _
      (Eventually.of_forall fun _ => Nat.zero_le _) F)
    (hCfin := fun j i κ => finite_lowerApproximant_zero S hθ _ _ j)
    (γ := γ) (hlow := fun i κ => by rw [← hγ i κ]; exact (hlim i κ).1)
    (hup := fun i κ => by rw [← hγ i κ]; exact (hlim i κ).2) (s := a b) (hs := hsum')

end B0175

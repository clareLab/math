module

public import B0175.Entropy.Coinduction

@[expose] public section

namespace B0175

open Filter

variable {G A : Type*} [Group G]

theorem exactMicrostates_subset_topologicalMicrostates (X : Set (G → A)) (N : Subgroup G)
    (W : Finset G) {δ : ℝ} (hδ : 0 ≤ δ) :
    exactMicrostates N X ⊆ topologicalMicrostates X N W δ := by
  intro φ hφ
  simp only [topologicalMicrostates, Set.mem_ofPred_eq]
  have hempty : IsEmpty {v : G ⧸ N // ∀ x ∈ X, ∃ w ∈ W, x w ≠ φ (w⁻¹ • v)} := by
    refine ⟨fun ⟨v, hv⟩ => ?_⟩
    obtain ⟨w, _, hw⟩ := hv _ (hφ v)
    exact hw rfl
  rw [Nat.card_of_isEmpty, Nat.cast_zero]
  exact mul_nonneg hδ (Nat.cast_nonneg _)

theorem coordinateSoficTopologicalEntropy_le [Finite A] (X : Set (G → ℕ → A))
    (c : ℕ → Subgroup G) (hc : ∀ j, (c j).FiniteIndex) :
    coordinateSoficTopologicalEntropy X c ≤ ⨆ K : ℕ, ⨅ (K' : ℕ) (_ : K ≤ K'),
      soficTopologicalEntropy (firstCoordinates K' '' X) c := by
  unfold coordinateSoficTopologicalEntropy soficTopologicalEntropy
  refine iSup_mono fun K => iInf_mono fun K' => iInf_mono fun h => iInf_mono fun W =>
    iInf_mono fun δ => iInf_mono fun _ => limsup_le_limsup (Eventually.of_forall fun j => ?_)
  have := hc j
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) (ENNReal.log_monotone ?_)
  exact_mod_cast Nat.card_image_le (Set.toFinite _)

theorem le_coordinateSoficTopologicalEntropy (X : Set (G → ℕ → A)) (c : ℕ → Subgroup G)
    (hc : ∀ j, (c j).FiniteIndex) [Finite A] (K : ℕ) :
    ⨅ (K' : ℕ) (h : K ≤ K'), limsup (fun j => ENNReal.log (Nat.card
      (restrictCoordinates h '' exactMicrostates (c j) (firstCoordinates K' '' X))) /
          ((c j).index : EReal)) atTop ≤ coordinateSoficTopologicalEntropy X c := by
  unfold coordinateSoficTopologicalEntropy
  refine le_iSup_of_le K (iInf_mono fun K' => iInf_mono fun h => le_iInf fun W =>
    le_iInf fun δ => le_iInf fun hδ => limsup_le_limsup (Eventually.of_forall fun j => ?_))
  have := hc j
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' _) (ENNReal.log_monotone ?_)
  exact_mod_cast Nat.card_mono (Set.toFinite _)
    (Set.image_mono (exactMicrostates_subset_topologicalMicrostates _ (c j) W hδ.le))

end B0175

module

public import B0165.Geometry.AffineLaw

@[expose] public section

namespace B0165

open Finset Real Classical

noncomputable section

variable {k : ℕ}

abbrev SampleChoice (k : ℕ) : Type :=
  AffineLinear k × (Fin k → TriplePoint) × (Fin k → Bool)

def sampleChoice (ω : AffineSample k) : SampleChoice k := (ω.1, ω.2.2)

theorem card_point_choice {S : Type} (G : SampleChoice k → S) (x : AffineSpace k) (s : S)
    (u : Finset (AffineSample k))
    (hu : ∀ ω, ω ∈ u ↔ samplePoint ω = x ∧ G (sampleChoice ω) = s) :
    u.card = (univ.filter fun z => G z = s).card := by
  refine card_nbij' sampleChoice (fun z => (z.1, x - z.1 (basePoint z.2.1), z.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    rw [mem_coe, hu] at hω
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact hω.2
  · intro z hz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz
    rw [mem_coe, hu]
    refine ⟨?_, hz⟩
    simp [samplePoint, affineApply]
  · intro ω hω
    rw [mem_coe, hu] at hω
    obtain ⟨f, t, τ, c⟩ := ω
    simp only [samplePoint, affineApply] at hω
    simp only [sampleChoice, Prod.mk.injEq, true_and, and_true]
    rw [← hω.1]
    abel
  · intro z _
    rfl

theorem card_choice {S : Type} (G : SampleChoice k → S) (s : S) (u : Finset (AffineSample k))
    (hu : ∀ ω, ω ∈ u ↔ G (sampleChoice ω) = s) :
    u.card = Fintype.card (AffineSpace k) * (univ.filter fun z => G z = s).card := by
  rw [← card_univ, ← card_product]
  refine card_nbij' (fun ω => (ω.2.1, sampleChoice ω)) (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    rw [mem_coe, hu] at hω
    simp only [coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_univ, Set.mem_ofPred_eq]
    exact hω
  · intro p hp
    simp only [coe_product, coe_univ, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_univ, Set.mem_ofPred_eq] at hp
    rw [mem_coe, hu]
    exact hp
  · intro ω _
    rfl
  · intro p _
    rfl

def firstDirections (ω : AffineSample k) : Finset (AffineSpace k) :=
  spanSet (sampleFrame id ω)

def secondDirections (ω : AffineSample k) : Finset (AffineSpace k) :=
  spanSet (sampleFrame negateCoins ω)

theorem law_point_directions (x : AffineSpace k) (d d' : Finset (AffineSpace k)) :
    law (sampleWeight k) (fun ω => (samplePoint ω, firstDirections ω, secondDirections ω))
        (x, d, d') =
      law (sampleWeight k) (fun ω => (firstDirections ω, secondDirections ω)) (d, d') /
        Fintype.card (AffineSpace k) := by
  set G : SampleChoice k → Finset (AffineSpace k) × Finset (AffineSpace k) := fun z =>
    (spanSet fun j => z.1 (directionA z.2.1 z.2.2 j),
      spanSet fun j => z.1 (directionA z.2.1 (negateCoins z.2.2) j)) with hG
  rw [law_sampleWeight, law_sampleWeight,
    card_point_choice G x (d, d') _ (fun ω => by
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, hG, sampleChoice,
        firstDirections, secondDirections]; exact Iff.rfl),
    card_choice G (d, d') _ (fun ω => by
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, hG, sampleChoice,
        firstDirections, secondDirections]; exact Iff.rfl)]
  have : (0 : ℝ) < Fintype.card (AffineSpace k) := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

theorem isComplementPair_sample (ω : AffineSample k) :
    IsComplementPair (firstDirections ω) (secondDirections ω) :=
  isComplementPair_directions ω.1 ω.2.2.1 ω.2.2.2

theorem mutualInfo_flats_le :
    mutualInfo (sampleWeight k) (sampleFlat id) (sampleFlat negateCoins) ≤
      mutualInfo (sampleWeight k) (sampleFrame id) (sampleFrame negateCoins) :=
  (mutualInfo_translate_le isLaw_sampleWeight samplePoint firstDirections secondDirections
    law_point_directions fun ω _ => isComplementPair_sample ω).trans
    (mutualInfo_comp_comp_le isLaw_sampleWeight _ _ spanSet spanSet)

theorem entropy_frame_le (κ : (Fin k → Bool) → Fin k → Bool) (hκ : κ = id ∨ κ = negateCoins) :
    entropy (sampleWeight k) (sampleFrame κ) ≤
      log (Nat.card {s : Fin k → AffineSpace k // LinearIndependent (ZMod 2) s}) := by
  refine (entropy_le_log_card isLaw_sampleWeight _).trans (log_le_log ?_ ?_)
  · have : 0 < (supportImage (sampleWeight k) (sampleFrame κ)).card := by
      refine card_pos.2 ⟨_, mem_supportImage.2 ⟨(LinearEquiv.refl _ _, 0,
        fun _ => (⟨(0, 0), by decide⟩ : TriplePoint), fun _ => true), ?_, rfl⟩⟩
      unfold sampleWeight
      exact div_pos one_pos card_affineSample_pos
    exact_mod_cast this
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Nat.cast_le.2 (card_le_card fun s hs => ?_)
    obtain ⟨ω, -, rfl⟩ := mem_supportImage.1 hs
    simp only [mem_filter, mem_univ, true_and]
    rcases hκ with rfl | rfl
    · exact linearIndependent_directionA ω.1 ω.2.2.1 ω.2.2.2
    · exact linearIndependent_directionB ω.1 ω.2.2.1 ω.2.2.2

def sampleCoordinates (ω : AffineSample k) : (Fin k → TriplePoint) × (Fin k → Bool) := ω.2.2

theorem entropy_frames_ge :
    log (Fintype.card (AffineLinear k)) ≤
      entropy (sampleWeight k) (fun ω => (sampleFrame id ω, sampleFrame negateCoins ω)) := by
  have hμ := isLaw_sampleWeight (k := k)
  have h1 := mutualInfo_nonneg hμ (fun ω => (sampleFrame id ω, sampleFrame negateCoins ω))
    sampleCoordinates
  have h2 : entropy (sampleWeight k) (fun ω =>
      ((sampleFrame id ω, sampleFrame negateCoins ω), sampleCoordinates ω)) =
      entropy (sampleWeight k) (fun ω => (ω.1, sampleCoordinates ω)) := by
    refine entropy_congr hμ.1 fun ω ω' _ _ => ?_
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hA, hB⟩, hZ⟩
      refine ⟨?_, hZ⟩
      obtain ⟨f, t, τ, c⟩ := ω
      obtain ⟨f', t', τ', c'⟩ := ω'
      simp only [sampleCoordinates, Prod.mk.injEq] at hZ
      obtain ⟨rfl, rfl⟩ := hZ
      exact linearEquiv_eq_of_directions τ c (fun j => congrFun hA j)
        (fun j => congrFun hB j)
    · rintro ⟨hf, hZ⟩
      obtain ⟨f, t, τ, c⟩ := ω
      obtain ⟨f', t', τ', c'⟩ := ω'
      simp only [sampleCoordinates, Prod.mk.injEq] at hZ hf
      obtain ⟨rfl, rfl⟩ := hZ
      subst hf
      exact ⟨⟨rfl, rfl⟩, rfl⟩
  have h3 : entropy (sampleWeight k) (fun ω => (ω.1, sampleCoordinates ω)) =
      log (Fintype.card (AffineLinear k) * (3 ^ k * 2 ^ k)) := by
    rw [entropy_eq_of_law_eq hμ _ (1 / (Fintype.card (AffineLinear k) * (3 ^ k * 2 ^ k)))]
    · rw [one_div, log_inv, neg_neg]
    · intro ω _
      rw [law_sampleWeight, card_choice (fun z => (z.1, z.2)) (ω.1, sampleCoordinates ω) _
        (fun ω' => by simp only [mem_filter, mem_univ, true_and]; rfl)]
      rw [card_eq_of_mem_iff (t := {(ω.1, sampleCoordinates ω)}) (fun z => by simp),
        card_singleton, card_affineSample, card_affineSpace]
      have : (0 : ℝ) < Fintype.card (AffineLinear k) := by exact_mod_cast card_affineLinear_pos
      push_cast
      field_simp
  have h4 : entropy (sampleWeight k) sampleCoordinates ≤ log (3 ^ k * 2 ^ k) := by
    refine (entropy_le_log_card hμ _).trans (log_le_log ?_ ?_)
    · have : 0 < (supportImage (sampleWeight k) sampleCoordinates).card := by
        refine card_pos.2 ⟨_, mem_supportImage.2 ⟨(LinearEquiv.refl _ _, 0,
          fun _ => (⟨(0, 0), by decide⟩ : TriplePoint), fun _ => true), ?_, rfl⟩⟩
        unfold sampleWeight
        exact div_pos one_pos card_affineSample_pos
      exact_mod_cast this
    · have := card_le_univ (supportImage (sampleWeight k) sampleCoordinates)
      rw [Fintype.card_prod, card_configuration, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at this
      exact_mod_cast this
  unfold mutualInfo at h1
  rw [h2, h3] at h1
  have hpos : (0 : ℝ) < Fintype.card (AffineLinear k) := by exact_mod_cast card_affineLinear_pos
  rw [log_mul hpos.ne' (by positivity)] at h1
  linarith

theorem entropy_sample_le {S : Type} (F : AffineSample k → S) :
    entropy (sampleWeight k) F ≤ log (Fintype.card (AffineSample k)) := by
  refine (entropy_le_log_card isLaw_sampleWeight _).trans (log_le_log ?_ ?_)
  · have : 0 < (supportImage (sampleWeight k) F).card := by
      refine card_pos.2 ⟨_, mem_supportImage.2 ⟨(LinearEquiv.refl _ _, 0,
        fun _ => (⟨(0, 0), by decide⟩ : TriplePoint), fun _ => true), ?_, rfl⟩⟩
      unfold sampleWeight
      exact div_pos one_pos card_affineSample_pos
    exact_mod_cast this
  · unfold supportImage
    exact_mod_cast card_image_le.trans (card_le_univ _)

theorem mutualInfo_point_map :
    mutualInfo (sampleWeight k) samplePoint sampleMap = k * log (4 / 3) := by
  have hμ := isLaw_sampleWeight (k := k)
  have hE := isUniformEdge_sample (k := k)
  have hb := isBiregular_imageIncidence (k := k)
  rw [mutualInfo, hE.entropy_fst hμ hb, hE.entropy_snd hμ hb, hE.entropy_pair hμ,
    edgeCount_imageIncidence, Fintype.card_prod, card_affineSpace]
  have hpos : (0 : ℝ) < Fintype.card (AffineLinear k) := by exact_mod_cast card_affineLinear_pos
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_div (by norm_num) (by norm_num), log_pow,
    log_pow]
  ring

end

end B0165

module

public import B0165.Geometry.AffineSpectrum

@[expose] public section

namespace B0165

open Finset Classical

noncomputable section

variable {k : ℕ}

abbrev AffineSample (k : ℕ) : Type :=
  AffineLinear k × AffineSpace k × (Fin k → TriplePoint) × (Fin k → Bool)

def sampleWeight (k : ℕ) (_ : AffineSample k) : ℝ := 1 / Fintype.card (AffineSample k)

def samplePoint (ω : AffineSample k) : AffineSpace k :=
  affineApply (ω.1, ω.2.1) (basePoint ω.2.2.1)

def sampleMap (ω : AffineSample k) : AffineMaps k := (ω.1, ω.2.1)

def sampleFrame (κ : (Fin k → Bool) → Fin k → Bool) (ω : AffineSample k) :
    Fin k → AffineSpace k :=
  fun j => ω.1 (directionA ω.2.2.1 (κ ω.2.2.2) j)

def sampleFlat (κ : (Fin k → Bool) → Fin k → Bool) (ω : AffineSample k) :
    Finset (AffineSpace k) :=
  translate (samplePoint ω) (spanSet (sampleFrame κ ω))

def negateCoins (c : Fin k → Bool) : Fin k → Bool := fun j => !c j

theorem card_affineSample : (Fintype.card (AffineSample k) : ℝ) =
    Fintype.card (AffineLinear k) * 4 ^ k * 3 ^ k * 2 ^ k := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, card_affineSpace (k := k),
    card_configuration (k := k), Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  ring

theorem card_affineSample_pos : (0 : ℝ) < Fintype.card (AffineSample k) := by
  have : Nonempty (AffineSample k) :=
    ⟨(LinearEquiv.refl _ _, 0, fun _ => (⟨(0, 0), by decide⟩ : TriplePoint), fun _ => true)⟩
  exact_mod_cast Fintype.card_pos

theorem isLaw_sampleWeight : IsLaw (sampleWeight k) := by
  refine ⟨fun _ => by unfold sampleWeight; positivity, ?_⟩
  unfold sampleWeight
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp [card_affineSample_pos.ne']

theorem law_sampleWeight {S : Type} (F : AffineSample k → S) (s : S) :
    law (sampleWeight k) F s =
      ((univ.filter fun ω => F ω = s).card : ℝ) / Fintype.card (AffineSample k) := by
  unfold law sampleWeight
  rw [sum_const, nsmul_eq_mul]
  ring

theorem sampleFlat_eq (κ : (Fin k → Bool) → Fin k → Bool) (ω : AffineSample k) :
    sampleFlat κ ω = (planeFlat ω.2.2.1 (κ ω.2.2.2)).image (affineApply (sampleMap ω)) := by
  unfold sampleFlat planeFlat translate spanSet samplePoint sampleFrame sampleMap affineApply
  rw [image_image, image_image, image_image]
  refine image_congr fun w _ => ?_
  simp only [Function.comp_apply, map_add, map_sum, map_smul]
  abel

def inverseMap (y : AffineMaps k) (v : AffineSpace k) : AffineSpace k := y.1.symm (v - y.2)

theorem inverseMap_affineApply (y : AffineMaps k) (v : AffineSpace k) :
    inverseMap y (affineApply y v) = v := by
  simp [inverseMap, affineApply]

theorem affineApply_inverseMap (y : AffineMaps k) (v : AffineSpace k) :
    affineApply y (inverseMap y v) = v := by
  simp [inverseMap, affineApply]

theorem image_affineApply_eq_iff (y : AffineMaps k) (F a : Finset (AffineSpace k)) :
    F.image (affineApply y) = a ↔ F = a.image (inverseMap y) := by
  constructor
  · rintro rfl
    rw [image_image]
    simp [Function.comp_def, inverseMap_affineApply]
  · rintro rfl
    rw [image_image]
    simp [Function.comp_def, affineApply_inverseMap]

def IsPlaneFlat (a : Finset (AffineSpace k)) : Prop :=
  ∃ τ c, planeFlat τ c = a

theorem card_coins_eq (τ : Fin k → TriplePoint) (a : Finset (AffineSpace k)) :
    (univ.filter fun c : Fin k → Bool => planeFlat τ c = a).card =
      if IsPlaneFlat a ∧ basePoint τ ∈ a then 1 else 0 := by
  by_cases ha : IsPlaneFlat a
  · obtain ⟨τ', c', rfl⟩ := ha
    rw [card_coins_planeFlat]
    simp only [show IsPlaneFlat (planeFlat τ' c') from ⟨τ', c', rfl⟩, true_and]
  · rw [ite_eq_right (fun h => ha h.1), card_eq_zero, filter_eq_empty_iff]
    intro c _ hc
    exact ha ⟨τ, c, hc⟩

theorem card_coins_negate_eq (τ : Fin k → TriplePoint) (a : Finset (AffineSpace k)) :
    (univ.filter fun c : Fin k → Bool => planeFlat τ (negateCoins c) = a).card =
      if IsPlaneFlat a ∧ basePoint τ ∈ a then 1 else 0 := by
  rw [← card_coins_eq τ a]
  refine card_nbij' negateCoins negateCoins ?_ ?_ ?_ ?_
  · intro c hc
    simpa using hc
  · intro c hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc ⊢
    have : negateCoins (negateCoins c) = c := funext fun j => by simp [negateCoins]
    rw [this]
    exact hc
  · intro c _
    exact funext fun j => by simp [negateCoins]
  · intro c _
    exact funext fun j => by simp [negateCoins]

theorem card_eq_of_mem_iff {α : Type} {s t : Finset α} (h : ∀ a, a ∈ s ↔ a ∈ t) :
    s.card = t.card := congrArg _ (Finset.ext h)

theorem card_sample_fiber_map (y : AffineMaps k)
    (Q : (Fin k → TriplePoint) → (Fin k → Bool) → Prop) (s : Finset (AffineSample k))
    (hs : ∀ ω, ω ∈ s ↔ sampleMap ω = y ∧ Q ω.2.2.1 ω.2.2.2) :
    s.card = ∑ τ, (univ.filter fun c => Q τ c).card := by
  rw [← card_sigma]
  refine card_nbij' (fun ω => ⟨ω.2.2.1, ω.2.2.2⟩) (fun q => (y.1, y.2, q.1, q.2)) ?_ ?_ ?_ ?_
  · intro ω hω
    rw [mem_coe, hs] at hω
    simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, coe_filter, mem_univ,
      true_and, Set.mem_ofPred_eq]
    exact hω.2
  · intro q hq
    simp only [coe_sigma, Set.mem_sigma_iff, coe_univ, Set.mem_univ, coe_filter, mem_univ,
      true_and, Set.mem_ofPred_eq] at hq
    rw [mem_coe, hs]
    exact ⟨rfl, hq⟩
  · intro ω hω
    rw [mem_coe, hs] at hω
    obtain ⟨f, t, τ, c⟩ := ω
    simp only [sampleMap] at hω
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hω
    rfl
  · intro q _
    rfl

theorem law_point_map_flat (κ : (Fin k → Bool) → Fin k → Bool)
    (hκ : ∀ τ a, (univ.filter fun c : Fin k → Bool => planeFlat τ (κ c) = a).card =
      if IsPlaneFlat a ∧ basePoint τ ∈ a then 1 else 0)
    (x : AffineSpace k) (y : AffineMaps k) (a : Finset (AffineSpace k)) :
    law (sampleWeight k) (fun ω => (samplePoint ω, sampleMap ω, sampleFlat κ ω)) (x, y, a) =
      (if x ∈ a then 1 else 0) *
        ((if IsPlaneFlat (a.image (inverseMap y)) then 1 else 0) /
          Fintype.card (AffineSample k)) := by
  set a' := a.image (inverseMap y) with ha'
  rw [law_sampleWeight, card_sample_fiber_map y (fun τ c => affineApply y (basePoint τ) = x ∧
    planeFlat τ (κ c) = a') _ (fun ω => ?_)]
  · have h2 : ∀ τ (t : Finset (Fin k → Bool)),
        (∀ c, c ∈ t ↔ affineApply y (basePoint τ) = x ∧ planeFlat τ (κ c) = a') →
        (t.card : ℝ) = if affineApply y (basePoint τ) = x then
          (if IsPlaneFlat a' ∧ basePoint τ ∈ a' then 1 else 0) else 0 := by
      intro τ t ht
      split_ifs with hτ hc
      · rw [card_eq_of_mem_iff (t := univ.filter fun c => planeFlat τ (κ c) = a')
          (fun c => by rw [ht, mem_filter]; simp [hτ]), hκ τ a', ite_eq_left hc]
        simp
      · rw [card_eq_of_mem_iff (t := univ.filter fun c => planeFlat τ (κ c) = a')
          (fun c => by rw [ht, mem_filter]; simp [hτ]), hκ τ a', ite_eq_right hc]
        simp
      · rw [card_eq_of_mem_iff (t := ∅) (fun c => by rw [ht]; simp [hτ])]
        simp
    rw [Nat.cast_sum, sum_congr rfl fun τ _ => h2 τ _ fun c => by
      simp only [mem_filter, mem_univ, true_and]]
    have hmem : ∀ τ, affineApply y (basePoint τ) = x → (basePoint τ ∈ a' ↔ x ∈ a) := by
      intro τ hτ
      rw [ha', mem_image]
      constructor
      · rintro ⟨v, hv, he⟩
        rw [← hτ, ← he, affineApply_inverseMap]
        exact hv
      · intro hx
        exact ⟨x, hx, by rw [← hτ, inverseMap_affineApply]⟩
    by_cases hflat : IsPlaneFlat a' ∧ x ∈ a
    · obtain ⟨⟨τ', c', hτ'⟩, hx⟩ := hflat
      have hin : inverseMap y x ∈ planeFlat τ' c' := by
        rw [hτ', ha']
        exact mem_image_of_mem _ hx
      obtain ⟨τ₀, hτ₀⟩ := exists_basePoint_of_mem_planeFlat hin
      have hτ₀x : affineApply y (basePoint τ₀) = x := by rw [hτ₀, affineApply_inverseMap]
      rw [sum_eq_single τ₀]
      · rw [ite_eq_left hτ₀x, ite_eq_left ⟨⟨τ', c', hτ'⟩, (hmem τ₀ hτ₀x).2 hx⟩, ite_eq_left hx,
          ite_eq_left ⟨τ', c', hτ'⟩]
        simp
      · intro τ _ hne
        rw [ite_eq_right]
        intro h
        apply hne
        apply basePoint_injective
        apply affineApply_injective y
        rw [h, hτ₀x]
      · simp
    · rw [sum_eq_zero]
      · rcases not_and_or.1 hflat with h | h
        · simp [h]
        · simp [h]
      · intro τ _
        split_ifs with h1 h3
        · exact absurd ⟨h3.1, (hmem τ h1).1 h3.2⟩ hflat
        · rfl
        · rfl
  · simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, ?_, ?_⟩
      · rw [← h2]
        exact h1
      · rw [← image_affineApply_eq_iff, ← h3, sampleFlat_eq, h2]
    · rintro ⟨h2, h1, h3⟩
      refine ⟨?_, h2, ?_⟩
      · rw [samplePoint, show ((ω.1, ω.2.1) : AffineMaps k) = sampleMap ω from rfl, h2]
        exact h1
      · rw [sampleFlat_eq, h2, image_affineApply_eq_iff]
        exact h3

theorem condMutualInfo_flat_eq_zero (κ : (Fin k → Bool) → Fin k → Bool)
    (hκ : ∀ τ a, (univ.filter fun c : Fin k → Bool => planeFlat τ (κ c) = a).card =
      if IsPlaneFlat a ∧ basePoint τ ∈ a then 1 else 0) :
    condMutualInfo (sampleWeight k) samplePoint sampleMap (sampleFlat κ) = 0 :=
  condMutualInfo_eq_zero_of_factor isLaw_sampleWeight _ _ _
    (fun x a => if x ∈ a then 1 else 0)
    (fun y a => (if IsPlaneFlat (a.image (inverseMap y)) then 1 else 0) /
      Fintype.card (AffineSample k))
    (fun x y a => law_point_map_flat κ hκ x y a)

theorem isUniformEdge_sample :
    IsUniformEdge ImageIncidence (sampleWeight k) samplePoint sampleMap := by
  intro x y
  rw [law_sampleWeight, card_sample_fiber_map y (fun τ _ => affineApply y (basePoint τ) = x) _
    (fun ω => ?_)]
  · have h2 : ∀ τ (t : Finset (Fin k → Bool)),
        (∀ c, c ∈ t ↔ affineApply y (basePoint τ) = x) →
        (t.card : ℝ) = if affineApply y (basePoint τ) = x then 2 ^ k else 0 := by
      intro τ t ht
      split_ifs with hτ
      · rw [card_eq_of_mem_iff (t := univ) (fun c => by rw [ht]; simp [hτ]), card_univ,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        rfl
      · rw [card_eq_of_mem_iff (t := ∅) (fun c => by rw [ht]; simp [hτ])]
        simp
    rw [Nat.cast_sum, sum_congr rfl fun τ _ => h2 τ _ fun c => by
      simp only [mem_filter, mem_univ, true_and]]
    rw [edgeCount_imageIncidence, card_affineSample]
    split_ifs with hE
    · obtain ⟨τ₀, hτ₀⟩ := hE
      rw [sum_eq_single τ₀]
      · rw [ite_eq_left hτ₀]
        have : (0 : ℝ) < Fintype.card (AffineLinear k) := by exact_mod_cast card_affineLinear_pos
        field_simp
      · intro τ _ hne
        rw [ite_eq_right]
        intro h
        exact hne (basePoint_injective (affineApply_injective y (h.trans hτ₀.symm)))
      · simp
    · rw [sum_eq_zero]
      · simp
      · intro τ _
        rw [ite_eq_right]
        exact fun h => hE ⟨τ, h⟩
  · simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by rw [← h2]; exact h1⟩
    · rintro ⟨h2, h1⟩
      refine ⟨?_, h2⟩
      rw [samplePoint, show ((ω.1, ω.2.1) : AffineMaps k) = sampleMap ω from rfl, h2]
      exact h1

end

end B0165

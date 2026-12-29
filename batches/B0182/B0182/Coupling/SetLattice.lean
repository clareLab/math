module

public import B0182.Coupling.IndexSets

@[expose] public section

namespace B0182

open MeasureTheory ProbabilityTheory

def IsSetLattice {S : Type*} (Λ : Set (Set S)) : Prop :=
  ∀ T₁ ∈ Λ, ∀ T₂ ∈ Λ, T₁ ∪ T₂ ∈ Λ ∧ T₁ ∩ T₂ ∈ Λ

variable {S Ω : Type*} [MeasurableSpace Ω] [Finite S] [StandardBorelSpace Ω]

def HasCondIndepSubsets (μ : Measure (S → Ω)) [IsFiniteMeasure μ] (Λ : Set (Set S))
    (T : Set S) : Prop :=
  ∀ T₁ ∈ Λ, ∀ T₂ ∈ Λ, T₁ ⊆ T → T₂ ⊆ T → CondIndepIndexSets μ T₁ T₂

variable {μ : Measure (S → Ω)} [IsFiniteMeasure μ]

theorem hasCondIndepSubsets_union_of_minimal {Λ : Set (Set S)} (hΛ : IsSetLattice Λ)
    {T₁ T₂ F : Set S} (h1 : T₁ ∈ Λ) (h2 : T₂ ∈ Λ) (hF : F ∈ Λ)
    (hc1 : HasCondIndepSubsets μ Λ T₁) (hc2 : HasCondIndepSubsets μ Λ T₂)
    (h12 : CondIndepIndexSets μ T₁ T₂) (hFT : F ⊆ T₁)
    (hmin : ∀ G ∈ Λ, (∃ x ∈ G ∩ F, x ∉ T₂) → F ⊆ G) :
    HasCondIndepSubsets μ Λ (F ∪ T₂) ∧ CondIndepIndexSets μ (F ∪ T₂) T₁ := by
  have h2F := condIndepIndexSets_three h12
    (hc1 _ (hΛ _ h1 _ h2).2 _ hF Set.inter_subset_left hFT)
    (condIndepIndexSets_of_superset (hFT.trans Set.subset_union_left)) (fun x hx => hFT hx.2)
  have obs : ∀ Q ∈ Λ, Q ⊆ T₂ → CondIndepIndexSets μ F Q := fun Q hQ hQT =>
    (condIndepIndexSets_three h2F.1 (hc2 _ (hΛ _ h2 _ hF).2 _ hQ Set.inter_subset_left hQT)
      (condIndepIndexSets_of_superset (hQT.trans Set.subset_union_left))
      (fun x hx => hQT hx.2)).1
  have hsub : ∀ W, W ⊆ F ∪ T₂ → ¬ (∃ x ∈ W ∩ F, x ∉ T₂) → W ⊆ T₂ := by
    intro W hW hWF x hx
    rcases hW hx with h | h
    · by_contra hxT
      exact hWF ⟨x, ⟨hx, h⟩, hxT⟩
    · exact h
  have hdec : ∀ W, W ⊆ F ∪ T₂ → F ⊆ W → W = F ∪ (W ∩ T₂) := by
    intro W hW hFW
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · rcases hW hx with h | h
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rcases hx with h | h
      · exact hFW h
      · exact h.1
  have case3 : ∀ U ∈ Λ, ∀ V ∈ Λ, U ⊆ F ∪ T₂ → V ⊆ F ∪ T₂ → (∃ x ∈ U ∩ F, x ∉ T₂) →
      ¬ (∃ x ∈ V ∩ F, x ∉ T₂) → CondIndepIndexSets μ U V := by
    intro U hU V hV hUs hVs hUF hVF
    have hFU := hmin U hU hUF
    have hVT := hsub V hVs hVF
    have hU' : U ∩ T₂ ∈ Λ := (hΛ _ hU _ h2).2
    have r := condIndepIndexSets_three
      (hc2 _ hU' _ hV Set.inter_subset_right hVT)
      (obs _ (hΛ _ hU' _ hV).2 (Set.inter_subset_left.trans Set.inter_subset_right)).symm
      (obs _ (hΛ _ hU' _ hV).1 (Set.union_subset Set.inter_subset_right hVT)).symm
      (fun x hx => ⟨hFU hx.2, hVT hx.1⟩)
    have h := r.2.2
    rwa [Set.union_comm, ← hdec U hUs hFU] at h
  refine ⟨fun U hU V hV hUs hVs => ?_, ?_⟩
  · by_cases hUF : ∃ x ∈ U ∩ F, x ∉ T₂ <;> by_cases hVF : ∃ x ∈ V ∩ F, x ∉ T₂
    · have hFU := hmin U hU hUF
      have hFV := hmin V hV hVF
      have hU' : U ∩ T₂ ∈ Λ := (hΛ _ hU _ h2).2
      have hV' : V ∩ T₂ ∈ Λ := (hΛ _ hV _ h2).2
      have r1 := condIndepIndexSets_three
        (hc2 _ hU' _ hV' Set.inter_subset_right Set.inter_subset_right)
        (obs _ (hΛ _ hU' _ hV').2 (Set.inter_subset_left.trans Set.inter_subset_right)).symm
        (obs _ (hΛ _ hU' _ hV').1
          (Set.union_subset Set.inter_subset_right Set.inter_subset_right)).symm
        (fun x hx => ⟨hFU hx.2, hx.1.2⟩)
      have hVU : CondIndepIndexSets μ V (U ∩ T₂) := by
        have h := r1.2.1.symm
        rwa [Set.union_comm, ← hdec V hVs hFV] at h
      have r2 := condIndepIndexSets_three (C := U ∩ T₂) (condIndepIndexSets_of_superset hFV)
        (by rw [Set.inter_eq_right.2 hFV]; exact obs _ hU' Set.inter_subset_right)
        (by rw [Set.union_eq_left.2 hFV]; exact hVU) (fun x hx => hFV hx.1)
      have h := r2.2.1.symm
      rwa [← hdec U hUs hFU] at h
    · exact case3 U hU V hV hUs hVs hUF hVF
    · exact (case3 V hV U hU hVs hUs hVF hUF).symm
    · exact hc2 U hU V hV (hsub U hUs hUF) (hsub V hVs hVF)
  · have h := h2F.2.1.symm
    rwa [Set.union_comm T₂ F] at h

theorem hasCondIndepSubsets_union {Λ : Set (Set S)} (hΛ : IsSetLattice Λ) {T₁ T₂ : Set S}
    (h1 : T₁ ∈ Λ) (h2 : T₂ ∈ Λ) (hc1 : HasCondIndepSubsets μ Λ T₁)
    (hc2 : HasCondIndepSubsets μ Λ T₂) (h12 : CondIndepIndexSets μ T₁ T₂) :
    HasCondIndepSubsets μ Λ (T₁ ∪ T₂) := by
  classical
  suffices H : ∀ n, ∀ T₁ T₂ : Set S, (symmDiff T₁ T₂).ncard = n → T₁ ∈ Λ → T₂ ∈ Λ →
      HasCondIndepSubsets μ Λ T₁ → HasCondIndepSubsets μ Λ T₂ → CondIndepIndexSets μ T₁ T₂ →
        HasCondIndepSubsets μ Λ (T₁ ∪ T₂) from H _ T₁ T₂ rfl h1 h2 hc1 hc2 h12
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T₁ T₂ hn h1 h2 hc1 hc2 h12
  by_cases hsub : T₁ ⊆ T₂
  · rwa [Set.union_eq_right.2 hsub]
  · obtain ⟨x₀, hx₀1, hx₀2⟩ := Set.not_subset.1 hsub
    have hex : ∃ k, ∃ G ∈ Λ, G ⊆ T₁ ∧ (∃ x ∈ G, x ∉ T₂) ∧ G.ncard = k :=
      ⟨_, T₁, h1, subset_rfl, ⟨x₀, hx₀1, hx₀2⟩, rfl⟩
    obtain ⟨F, hFΛ, hFT, hFx, hFk⟩ := Nat.find_spec hex
    have hmin : ∀ G ∈ Λ, (∃ x ∈ G ∩ F, x ∉ T₂) → F ⊆ G := by
      intro G hG hGx
      by_contra hFG
      have hss : G ∩ F ⊂ F := Set.ssubset_iff_subset_ne.2 ⟨Set.inter_subset_right,
        fun e => hFG (e ▸ Set.inter_subset_left)⟩
      have hlt := Set.ncard_lt_ncard hss
      have hle := Nat.find_min' hex ⟨G ∩ F, (hΛ _ hG _ hFΛ).2,
        Set.inter_subset_right.trans hFT, hGx, rfl⟩
      omega
    obtain ⟨hcis, hind⟩ :=
      hasCondIndepSubsets_union_of_minimal hΛ h1 h2 hFΛ hc1 hc2 h12 hFT hmin
    obtain ⟨y, hyF, hyT⟩ := hFx
    have hsd : symmDiff (F ∪ T₂) T₁ ⊆ symmDiff T₁ T₂ := by
      intro x hx
      rw [Set.mem_symmDiff] at hx ⊢
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · right
        refine ⟨?_, hx2⟩
        rcases hx1 with h | h
        · exact absurd (hFT h) hx2
        · exact h
      · left
        exact ⟨hx1, fun h => hx2 (Or.inr h)⟩
    have hlt : (symmDiff (F ∪ T₂) T₁).ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsd).2 ⟨y, ?_, ?_⟩)
      · rw [Set.mem_symmDiff]
        exact Or.inl ⟨hFT hyF, hyT⟩
      · rw [Set.mem_symmDiff]
        rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact h (hFT hyF)
        · exact h (Or.inl hyF)
    have h := ih _ hlt (F ∪ T₂) T₁ rfl (hΛ _ hFΛ _ h2).1 h1 hcis hc1 hind
    have e : F ∪ T₂ ∪ T₁ = T₁ ∪ T₂ := by
      ext x
      simp only [Set.mem_union]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl (hFT h)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
    rwa [e] at h

end B0182

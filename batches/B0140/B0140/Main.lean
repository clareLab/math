module

public import B0140.Construction.Main
public import B0140.Family.Separation

@[expose] public section

namespace B0140

open B0047

def SaturatingStarsSpan (k : ℕ) : Prop :=
  ∃ P : Finset (Label k → ℕ), (∀ w ∈ P, familyF k (starCut w) = 0) ∧
    ∀ s, IsSymTable s → familyF k s = 0 → ∃ μ : (Label k → ℕ) → ℝ, s = ∑ w ∈ P, μ w • starCut w

theorem familyFailsAtBoundary_of (hB : ∀ k, SaturatingStarsSpan k) :
    ∀ k : ℕ, ∃ (p : ℕ) (_ : p.Prime) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (place : κ → Option (Label k)) (C : AddSubgroup (κ → ZMod p)) (c : ℝ),
    0 ≤ c ∧
    (∀ φ : Option (Label k) → Label k, IsMinCutTable fun S =>
        siteEntropy place (subgroupState C) (Finset.univ.filter fun v => φ v ∈ S)) ∧
    familyF k (minGeneralizedEntropy (siteLabelWeight c) (siteEntropy place (subgroupState C))) =
      -3 ∧
    ∃ (κ' : Type) (_ : Fintype κ') (_ : DecidableEq κ') (place' : κ' → Label k)
        (C' : AddSubgroup (κ' → ZMod p)), ∀ S,
      minGeneralizedEntropy (siteLabelWeight c) (siteEntropy place (subgroupState C)) S =
        siteEntropy place' (subgroupState C') S := by
  intro k
  obtain ⟨P, hP, hspan⟩ := hB k
  have : Nonempty (Label k) := ⟨⟨0, by omega⟩⟩
  exact exists_failure_of_starSpan (isLinearMap_familyF k) hP hspan
    (fun i j hij => exists_separating k hij) (familyF_fullGhzTable k) (familyF_witness k)
    (familyF_witness_add k)

theorem facetFamily_of (hA : ∀ k, IsHolographicEntropyInequality (familyF k))
    (hB : ∀ k, SaturatingStarsSpan k) :
    ∀ k : ℕ, IsHolographicEntropyInequality (familyF k) ∧
      ∀ t : Finset (Label k) → ℝ, IsSymTable t → familyF k t = 0 →
        t ∈ Submodule.span ℝ {s | IsMinCutTable s ∧ familyF k s = 0} := by
  intro k
  refine ⟨hA k, fun t ht hFt => ?_⟩
  obtain ⟨P, hP, hspan⟩ := hB k
  obtain ⟨μ, rfl⟩ := hspan t ht hFt
  exact Submodule.sum_mem _ fun w hw =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨isMinCutTable_starCut w, hP w hw⟩)

end B0140

module

public import B0176.Valuation.BoundedCriterion
public import B0176.Valuation.CosetLift
public import B0176.Valuation.ThresholdCosets

@[expose] public section

noncomputable section

namespace B0176.Series

open Matrix

universe u v w z

variable {K : Type u} [Field K] {X : Type w} {m r : ℕ} (P : Mat (Series K X) m r)
  {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
  {v : AddValuation K (WithTop Γ)}

theorem exists_lift_of_cofinalCoset (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (j : Fin r)
    (h : CofinalCoset (leadingThresholds P v j)) :
    ∃ σ : Fin r → Series K X, ConstantsVanish j (coeffs σ) ∧ (σ j).coeff [] = 1 ∧
      ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P := by
  obtain ⟨D, η, hfrom, hto⟩ := h
  refine exists_lift_of_coset (D := D) (η := -η) hsurj (fun δ hδ => ?_) (fun b hb => ?_)
  · obtain ⟨t, ⟨a, ha, he⟩, ht⟩ := hfrom δ hδ
    refine ⟨a, ha, ?_⟩
    rw [he, WithTop.coe_le_coe, show -η - δ = -(η + δ) by abel]
    exact neg_le_neg ht
  · by_cases hb0 : b = 0
    · exact ⟨0, D.zero_mem, by rw [hb0, v.map_zero]; exact le_top⟩
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hb0)
    obtain ⟨δ, hδ, ht⟩ := hto (-γ) ⟨b, hb, by rw [neg_neg, hγ]⟩
    refine ⟨δ, hδ, ?_⟩
    rw [← hγ, WithTop.coe_le_coe, show -η - δ = -(η + δ) by abel]
    simpa using neg_le_neg ht

theorem exists_lift_of_countable_cofinal (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hI : InterpolationOver Γ ℕ) (hn : NestedBallsCondition v) (hP : ∀ u, P *ᵥ u = 0 → u = 0)
    (j : Fin r) (s : ℕ → leadingThresholds P v j)
    (hs : ∀ δ : leadingThresholds P v j, ∃ n, δ ≤ s n) :
    ∃ σ : Fin r → Series K X, ConstantsVanish j (coeffs σ) ∧ (σ j).coeff [] = 1 ∧
      ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P := by
  by_cases hi : ConstantCosetsIntersect P (leadingThresholds P v j) v
  · exact exists_lift_of_intersect P j hi
  exact exists_lift_of_cofinalCoset P hsurj j
    (cofinalCoset_of_not_intersect hsurj hI hn (leadingThresholds_bddAbove P hP j) s hs hi)

theorem exists_cofinal_of_no_divisor {ι : Type z} [Countable ι] (j : Fin r)
    (hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0) (f : ι → K) (hf : ∀ i, f i ∈ leadingIdeal v P j)
    (h : ¬ ∃ a ∈ leadingIdeal v P j, a ≠ 0 ∧ ∀ i, v a ≤ v (f i)) :
    ∃ s : ℕ → leadingThresholds P v j, ∀ δ : leadingThresholds P v j, ∃ n, δ ≤ s n := by
  obtain ⟨g, hg, hg0⟩ := hj
  let T := leadingThresholds P v j
  have hex : ∀ a ∈ leadingIdeal v P j, a ≠ 0 → ∃ t : T, v a = (-t.val : Γ) := by
    intro a ha ha0
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr ha0)
    have he : v a = (↑(- -γ) : WithTop Γ) := by rw [neg_neg, hγ]
    exact ⟨⟨-γ, a, ha, he⟩, he⟩
  obtain ⟨t₀, -⟩ := hex g hg hg0
  have hseq : ∀ o : Option ι, ∃ t : T, ∀ i, o = some i → f i ≠ 0 → v (f i) = (-t.val : Γ) := by
    rintro (_ | i)
    · exact ⟨t₀, fun _ he => absurd he (by simp)⟩
    by_cases hi : f i = 0
    · refine ⟨t₀, fun k he hne => ?_⟩
      exact absurd ((Option.some.inj he) ▸ hi) hne
    obtain ⟨t, ht⟩ := hex _ (hf i) hi
    exact ⟨t, fun k he _ => by rw [← Option.some.inj he]; exact ht⟩
  choose t ht using hseq
  obtain ⟨s, hs⟩ := exists_surjective_nat (Option ι)
  refine ⟨t ∘ s, fun δ => ?_⟩
  obtain ⟨a, ha, he⟩ := δ.property
  have hne := ne_zero_of_val_eq he
  have hn : ¬ ∀ i, v a ≤ v (f i) := fun hc => h ⟨a, ha, hne, hc⟩
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hi0 : f i ≠ 0 := (v.ne_top_iff).mp (ne_of_lt (hi.trans_le le_top))
  obtain ⟨n, hn⟩ := hs (some i)
  rw [ht _ _ hn hi0, he, WithTop.coe_lt_coe, neg_lt_neg_iff] at hi
  exact ⟨n, hi.le⟩

theorem exists_countable_divisor [Countable X] (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hI : InterpolationOver Γ ℕ) (hn : NestedBallsCondition v)
    (hP : ∀ u, P *ᵥ u = 0 → u = 0) (j : Fin r) (hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0)
    {n : ℕ} (f : Fin n × List X → K) (hf : ∀ i, f i ∈ leadingIdeal v P j) :
    ∃ a ∈ leadingIdeal v P j, a ≠ 0 ∧ ∀ i, v a ≤ v (f i) := by
  by_contra h
  obtain ⟨s, hs⟩ := exists_cofinal_of_no_divisor P j hj f hf h
  obtain ⟨σ, hσ0, hσ1, hσN⟩ := exists_lift_of_countable_cofinal P hsurj hI hn hP j s hs
  exact h (exists_common_divisor_of_lift P hsurj hP hI.nat_sum j hj σ hσ0 hσ1 hσN f hf)

end B0176.Series

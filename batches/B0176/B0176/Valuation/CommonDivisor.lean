module

public import B0176.Valuation.SimultaneousLift

@[expose] public section

noncomputable section

namespace B0176

universe u v w z

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem exists_intermediate_value {A : Type w} {B : Type z}
    (hsurj : ∀ γ : Γ, ∃ x, v x = γ) (hI : InterpolationBetween Γ (Option A) (Option B))
    (p : A → K) (f : B → K) {β : Γ} {g : K} (hg : g ≠ 0)
    (h : ∀ b : K, b = g ∨ b ∈ Set.range f →
      (β : WithTop Γ) ≤ v b ∧ ∀ i, p i * b ∈ integer v) :
    ∃ a : K, a ≠ 0 ∧ (∀ i, p i * a ∈ integer v) ∧ ∀ j, v a ≤ v (f j) := by
  classical
  have hα : ∀ i : Option A, ∃ α : Γ, (∀ b, b = g ∨ b ∈ Set.range f → (α : WithTop Γ) ≤ v b) ∧
      ∀ k, i = some k → ∀ a, (α : WithTop Γ) ≤ v a → p k * a ∈ integer v := by
    rintro (_ | k)
    · exact ⟨β, fun b hb => (h b hb).1, fun _ he => absurd he (by simp)⟩
    by_cases hk : p k = 0
    · refine ⟨β, fun b hb => (h b hb).1, fun l he a _ => ?_⟩
      rw [← Option.some.inj he, hk, zero_mul]
      exact (integer v).zero_mem
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hk)
    refine ⟨-γ, fun b hb => ?_, fun l he a ha => ?_⟩
    · rw [← Series.integer_mul_iff hγ.symm, mul_comm]
      exact (h b hb).2 k
    · rw [← Option.some.inj he, mul_comm, Series.integer_mul_iff hγ.symm]
      exact ha
  choose α hlow hint using hα
  obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hg)
  have hδ : ∀ j : Option B, ∃ δ : Γ, (∀ i, α i ≤ δ) ∧
      ∀ k, j = some k → (δ : WithTop Γ) ≤ v (f k) := by
    have hg' : ∀ i, α i ≤ γ := fun i =>
      WithTop.coe_le_coe.mp (hγ.symm ▸ hlow i g (Or.inl rfl))
    rintro (_ | k)
    · exact ⟨γ, hg', fun _ he => absurd he (by simp)⟩
    by_cases hk : f k = 0
    · refine ⟨γ, hg', fun l he => ?_⟩
      rw [← Option.some.inj he, hk, v.map_zero]
      exact le_top
    obtain ⟨δ, he⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hk)
    refine ⟨δ, fun i => ?_, fun l hl => ?_⟩
    · rw [← WithTop.coe_le_coe, he]
      exact hlow i _ (Or.inr ⟨k, rfl⟩)
    · rw [← Option.some.inj hl, he]
  choose δ hle hupper using hδ
  obtain ⟨θ, hl, hu⟩ := hI α δ (fun i j => hle j i)
  obtain ⟨a, ha⟩ := hsurj θ
  refine ⟨a, ne_zero_of_val_eq ha, fun i => hint (some i) i rfl a ?_, fun j => ?_⟩
  · rw [ha]
    exact WithTop.coe_le_coe.mpr (hl _)
  · rw [ha]
    exact (WithTop.coe_le_coe.mpr (hu (some j))).trans (hupper _ j rfl)

namespace Series

open Matrix

variable {X : Type w} {m r : ℕ} (P : Mat (Series K X) m r)

theorem exists_common_divisor_of_lift (hsurj : ∀ γ : Γ, ∃ x, v x = γ)
    (hP : ∀ u, P *ᵥ u = 0 → u = 0) {n : ℕ} (hI : InterpolationOver Γ (ℕ ⊕ X))
    (j : Fin r) (hj : ∃ g ∈ leadingIdeal v P j, g ≠ 0) (σ : Fin r → Series K X)
    (hσ0 : ConstantsVanish j (coeffs σ)) (hσ1 : (σ j).coeff [] = 1)
    (hσN : ∀ a ∈ leadingIdeal v P j, (fun i => σ i * C a) ∈ integralPreimage v P)
    (f : Fin n × List X → K) (hf : ∀ t, f t ∈ leadingIdeal v P j) :
    ∃ a ∈ leadingIdeal v P j, a ≠ 0 ∧ ∀ t, v a ≤ v (f t) := by
  obtain ⟨β, hβ⟩ := leadingIdeal_lower_bound (v := v) P hP j
  obtain ⟨g, hg, hg0⟩ := hj
  obtain ⟨sA, hA⟩ := exists_surjective_of_le (mk_option_le (X := X) (n := m))
  obtain ⟨sB, hB⟩ := exists_surjective_of_le (mk_option_le (X := X) (n := n))
  let p := fun i : Fin m × List X => ((P *ᵥ σ) i.1).coeff i.2
  obtain ⟨a, ha, haI, hdiv⟩ := exists_intermediate_value hsurj
    (hI.interpolationBetween sA hA sB hB) p f (β := β) hg0 (by
      intro b hb
      have hbI : b ∈ leadingIdeal v P j := by
        rcases hb with rfl | ⟨k, rfl⟩
        · exact hg
        · exact hf _
      refine ⟨hβ b hbI, fun i => ?_⟩
      have := hσN b hbI i.1 i.2
      rw [mulVec_mul_C, coeff_mul_C] at this
      exact this)
  refine ⟨a, ⟨fun i => σ i * C a, fun i w => ?_, fun i hi => ?_, ?_⟩, ha, hdiv⟩
  · rw [mulVec_mul_C, coeff_mul_C]
    exact haI (i, w)
  · change (σ i * C a).coeff [] = 0
    rw [coeff_mul_C, show (σ i).coeff [] = 0 from hσ0 i hi, zero_mul]
  · rw [coeff_mul_C, hσ1, one_mul]

end Series

end B0176

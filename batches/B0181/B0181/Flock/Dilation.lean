module

public import B0181.Flock.ExchangeEquations
public import B0181.Valuation.Dilation

@[expose] public section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [DecidableEq α] [Field K]
  {M : Matroid α} {ν : Finset α → ℤ} {σ : K ≃+* K} {c : Finset α → α → α → K}

theorem exchangeCoefficient_refinement {a b : α → ℤ} {q : ℤ}
    (hs : initialBases M (fun C => q * ν C) a ⊆ initialBases M ν b)
    {B : Finset α} (hb : B ∈ initialBases M (fun C => q * ν C) a)
    {i : α} (hi : i ∈ B) (j : α) :
    exchangeCoefficient (initialBases M (fun C => q * ν C) a) c B i j =
      (if a j - q * b j = a i - q * b i then exchangeCoefficient (initialBases M ν b) c B i j
        else 0) ∧
    (exchangeCoefficient (initialBases M ν b) c B i j ≠ 0 → a j - q * b j ≤ a i - q * b i) := by
  by_cases hj : j ∈ B
  · by_cases he : j = i <;> simp [exchangeCoefficient, hj, he, hi]
  by_cases h : insert j (B.erase i) ∈ initialBases M ν b
  · obtain ⟨hl, he⟩ := exchange_refinement hb (hs hb) hi hj h
    simp [exchangeCoefficient, hj, he, h, hl]
  have hn := mt (@hs _) h
  simp [exchangeCoefficient, hj, h, hn]

theorem SatisfiesExchangeEquations.restrict {S T : Set (Finset α)}
    (h : SatisfiesExchangeEquations S ν σ c)
    (w : α → ℤ) (hs : T ⊆ S)
    (he : ∀ B ∈ T, ∀ i ∈ B, ∀ j,
      exchangeCoefficient T c B i j =
        (if w j = w i then exchangeCoefficient S c B i j else 0) ∧
      (exchangeCoefficient S c B i j ≠ 0 → w j ≤ w i)) :
    SatisfiesExchangeEquations T ν σ c := by
  intro B hb C hc i hi j
  rw [(he B hb i hi j).1]
  split_ifs with hj
  · rw [← h B (hs hb) C (hs hc) i hi j]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨h₁, h₂⟩ := he B hb i hi k
    obtain ⟨h₃, h₄⟩ := he C hc k hk j
    rw [h₁, h₃]
    by_cases hbk : exchangeCoefficient S c B i k = 0
    · simp [hbk]
    by_cases hcj : exchangeCoefficient S c C k j = 0
    · simp [hcj]
    have hki := h₂ hbk
    have hjk := h₄ hcj
    rw [ite_eq_left (show w k = w i by omega), ite_eq_left (show w j = w k by omega)]
  · apply Finset.sum_eq_zero
    intro k hk
    rw [(he B hb i hi k).1, (he C hc k hk j).1]
    split_ifs <;> first | omega | simp

theorem satisfiesExchangeEquations_dilation_iff (q : ℤ) (T : Set (Finset α)) :
    SatisfiesExchangeEquations T (fun B => q * ν B) σ c ↔
      SatisfiesExchangeEquations T ν (σ ^ q) c := by
  simp only [SatisfiesExchangeEquations, exchangeDifference, ← mul_sub, zpow_mul]

theorem SatisfiesMatrixCriterion.dilation [Fintype α] (hν : IsMatroidValuation M ν)
    {q : ℤ} (hq : 0 < q) (h : SatisfiesMatrixCriterion M ν (σ ^ q) c) :
    SatisfiesMatrixCriterion M (fun C => q * ν C) σ c := by
  rw [satisfiesMatrixCriterion_iff, satisfiesMatrixEquations_iff_exchange] at h ⊢
  rintro T ⟨a, rfl⟩
  let b := fun i => a i / q
  have hs := initialBases_dilation_subset hν hq a
  apply (satisfiesExchangeEquations_dilation_iff q _).mpr
  exact (h _ ⟨b, rfl⟩).restrict (fun i => a i - q * b i) hs
    (fun _ hb _ hi j => exchangeCoefficient_refinement hs hb hi j)

end B0181

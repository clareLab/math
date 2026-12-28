module

public import B0175.Entropy.HaarLowerBound

@[expose] public section

namespace B0175

open Filter Topology MeasureTheory

variable {G A : Type*} [Group G] [AddCommGroup A] [Fintype A] [DecidableEq A] [MeasurableSpace A]
  [MeasurableSingletonClass A] [MeasurableAdd A] {d : ℕ}

theorem coordinateSoficEntropy_productSubshift_eq (hd : 0 < d) {L : ℕ → Subgroup G}
    [∀ k, Infinite (G ⧸ L k)] {Y : ∀ k, AddSubgroup (L k → Fin d → A)}
    (hY : ∀ k, ∀ l₀ : L k, ∀ y ∈ Y k, (fun l => y (l₀ * l)) ∈ Y k)
    (W₀ : ∀ k, Finset (L k)) (P : ∀ k, AddSubgroup (W₀ k → Fin d → A))
    (hYZ : ∀ k, (Y k : Set (L k → Fin d → A)) ⊆ finiteTypeSubshift (L k) (W₀ k) (P k))
    {c : ℕ → Subgroup G} [∀ j, (c j).Normal] [∀ j, (c j).FiniteIndex]
    (hsep : ∀ k, ∀ g ∉ L k, ∀ᶠ j in atTop, g ∉ L k ⊔ c j)
    (C : ℕ → ∀ k, AddSubgroup (L k → Fin d → A))
    (hCinv : ∀ j k, ∀ l₀ : L k, ∀ y ∈ C j k, (fun l => y (l₀ * l)) ∈ C j k)
    (hCper : ∀ j k, ∀ y ∈ C j k, ∀ m : L k, (m : G) ∈ c j → ∀ l, y (m * l) = y l)
    (hpat : ∀ k (F : Finset (L k)), ∀ᶠ j in atTop,
      (fun y : L k → Fin d → A => fun f : F => y f) '' (C j k : Set _) =
        (fun y : L k → Fin d → A => fun f : F => y f) '' (Y k : Set _))
    {μ : Measure (G → ℕ → A)} [IsProbabilityMeasure μ]
    (hμX : μ (productSubshift d L Y : Set (G → ℕ → A)) = 1)
    (hinv : ∀ y ∈ productSubshift d L Y, μ.map (· + y) = μ) (γ : ℕ → ℝ) (hγ0 : ∀ k, 0 ≤ γ k)
    (hlow : ∀ k, Tendsto (fun j => Real.log (Nat.card (C j k)) /
      ((c j).subgroupOf (L k)).index) atTop (𝓝 (γ k)))
    (hup : ∀ k, Tendsto (fun j => Real.log (Nat.card (periodicPoints (L k) (c j)
      (finiteTypeSubshift (L k) (W₀ k) (P k)))) / ((c j).subgroupOf (L k)).index) atTop
        (𝓝 (γ k))) :
    coordinateSoficMeasureEntropy μ c = ((∑' k, ENNReal.ofReal (γ k) : ENNReal) : EReal) ∧
      coordinateSoficTopologicalEntropy (productSubshift d L Y : Set (G → ℕ → A)) c =
        ((∑' k, ENNReal.ofReal (γ k) : ENNReal) : EReal) := by
  have h1 := tsum_le_coordinateSoficMeasureEntropy_productSubshift hd hY hsep C hCinv hCper
    hpat hμX hinv γ hlow hγ0
  have h2 := coordinateSoficTopologicalEntropy_productSubshift_le hd L W₀ P Y hYZ c γ hγ0 hup
  have h3 := coordinateSoficMeasureEntropy_le_coordinateSoficTopologicalEntropy hμX
    (c := c) fun j => inferInstance
  exact ⟨le_antisymm (h3.trans h2) h1, le_antisymm h2 (h1.trans h3)⟩

end B0175

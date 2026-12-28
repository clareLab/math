module

public import B0175.Entropy.Variational
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Constructions

@[expose] public section

namespace B0175

open MeasureTheory Filter

variable {G A B : Type*} [Group G] (e : A ≃ B)

def relabel (x : G → A) : G → B := fun g => e (x g)

omit [Group G] in
theorem relabel_injective : Function.Injective (relabel (G := G) e) := by
  intro x y h
  funext g
  exact e.injective (congrFun h g)

theorem natCard_topologicalMicrostates_relabel (X : Set (G → A)) (N : Subgroup G)
    (W : Finset G) (δ : ℝ) :
    Nat.card (topologicalMicrostates (relabel e '' X) N W δ) =
      Nat.card (topologicalMicrostates X N W δ) := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) fun φ => ?_)
  have hset : ∀ v : G ⧸ N, (∀ x ∈ X, ∃ w ∈ W, x w ≠ φ (w⁻¹ • v)) ↔
      ∀ x ∈ relabel e '' X, ∃ w ∈ W, x w ≠ (Equiv.arrowCongr (Equiv.refl _) e φ) (w⁻¹ • v) := by
    intro v
    simp only [Set.forall_mem_image, relabel, Equiv.arrowCongr_apply, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_apply, id_eq, ne_eq, e.injective.eq_iff]
  have hc : Nat.card {v : G ⧸ N // ∀ x ∈ X, ∃ w ∈ W, x w ≠ φ (w⁻¹ • v)} =
      Nat.card {v : G ⧸ N // ∀ x ∈ relabel e '' X, ∃ w ∈ W,
        x w ≠ (Equiv.arrowCongr (Equiv.refl _) e φ) (w⁻¹ • v)} :=
    Nat.card_congr (Equiv.subtypeEquivRight hset)
  simp only [topologicalMicrostates, Set.mem_ofPred_eq]
  rw [hc]

theorem soficTopologicalEntropy_relabel (X : Set (G → A)) (c : ℕ → Subgroup G) :
    soficTopologicalEntropy (relabel e '' X) c = soficTopologicalEntropy X c := by
  simp only [soficTopologicalEntropy, natCard_topologicalMicrostates_relabel]

variable [MeasurableSpace A] [MeasurableSpace B] [Countable A] [Countable B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B]

omit [Group G] [Countable B] [MeasurableSingletonClass B] in
theorem measurable_relabel : Measurable (relabel (G := G) e) :=
  Measurable.of_eval fun g => (measurable_of_countable e).comp (measurable_pi_apply g)

omit [Countable B] in
theorem natCard_measureMicrostates_relabel (μ : Measure (G → A)) (N : Subgroup G)
    (W : Finset G) (δ : ℝ) :
    Nat.card (measureMicrostates (μ.map (relabel e)) N W δ) =
      Nat.card (measureMicrostates μ N W δ) := by
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e) fun φ => ?_)
  simp only [measureMicrostates, Set.mem_ofPred_eq]
  have hterm : ∀ π : W → A,
      |(Nat.card {v : G ⧸ N // ∀ w : W, φ ((w : G)⁻¹ • v) = π w} : ℝ) / N.index -
        (μ {x | ∀ w : W, x w = π w}).toReal| =
      |(Nat.card {v : G ⧸ N // ∀ w : W, (Equiv.arrowCongr (Equiv.refl _) e φ) ((w : G)⁻¹ • v) =
          (Equiv.arrowCongr (Equiv.refl _) e π) w} : ℝ) / N.index -
        ((μ.map (relabel e))
          {x | ∀ w : W, x w = (Equiv.arrowCongr (Equiv.refl _) e π) w}).toReal| := by
    intro π
    have h1 : Nat.card {v : G ⧸ N // ∀ w : W, φ ((w : G)⁻¹ • v) = π w} =
        Nat.card {v : G ⧸ N // ∀ w : W, (Equiv.arrowCongr (Equiv.refl _) e φ) ((w : G)⁻¹ • v) =
          (Equiv.arrowCongr (Equiv.refl _) e π) w} := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
      simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply,
        id_eq, e.injective.eq_iff]
    have h2 : (μ.map (relabel e)) {x | ∀ w : W, x w = (Equiv.arrowCongr (Equiv.refl _) e π) w} =
        μ {x | ∀ w : W, x w = π w} := by
      rw [Measure.map_apply (measurable_relabel e) (measurableSet_cylinder W _)]
      congr 1
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, relabel, Equiv.arrowCongr_apply,
        Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq, e.injective.eq_iff]
    rw [h1, h2]
  rw [finsum_congr hterm]
  rw [← finsum_comp_equiv (Equiv.arrowCongr (Equiv.refl W) e)]

omit [Countable B] in
theorem soficMeasureEntropy_relabel (μ : Measure (G → A)) (c : ℕ → Subgroup G) :
    soficMeasureEntropy (μ.map (relabel e)) c = soficMeasureEntropy μ c := by
  simp only [soficMeasureEntropy, natCard_measureMicrostates_relabel]

omit [MeasurableSpace A] [MeasurableSpace B] [Countable A] [Countable B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem shift_relabel (g : G) (x : G → A) :
    (fun h => relabel e x (g⁻¹ * h)) = relabel e (fun h => x (g⁻¹ * h)) := rfl

omit [MeasurableSpace A] [MeasurableSpace B] [Countable A] [Countable B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem shift_mem_relabel_image {X : Set (G → A)}
    (hX : ∀ g : G, ∀ x ∈ X, (fun h => x (g⁻¹ * h)) ∈ X)
    (g : G) {x : G → B} (hx : x ∈ relabel e '' X) : (fun h => x (g⁻¹ * h)) ∈ relabel e '' X := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨_, hX g y hy, rfl⟩

omit [Countable B] [MeasurableSingletonClass B] in
theorem map_relabel_shift (μ : Measure (G → A)) (hμ : ∀ g : G, μ.map (fun x h => x (g⁻¹ * h)) = μ)
    (g : G) : (μ.map (relabel e)).map (fun x h => x (g⁻¹ * h)) = μ.map (relabel e) := by
  have hsA : Measurable fun x : G → A => fun h => x (g⁻¹ * h) :=
    Measurable.of_eval fun h => measurable_pi_apply _
  have hsB : Measurable fun x : G → B => fun h => x (g⁻¹ * h) :=
    Measurable.of_eval fun h => measurable_pi_apply _
  rw [Measure.map_map hsB (measurable_relabel e)]
  have e1 : (fun x h => x (g⁻¹ * h)) ∘ relabel (G := G) e = relabel e ∘ fun x h => x (g⁻¹ * h) :=
    rfl
  rw [e1, ← Measure.map_map (measurable_relabel e) hsA, hμ g]

omit [Group G] [Countable B] [MeasurableSingletonClass B] in
theorem map_relabel_image (μ : Measure (G → A)) [IsProbabilityMeasure μ] {X : Set (G → A)}
    (hX : μ X = 1) : μ.map (relabel e) (relabel e '' X) = 1 := by
  have : IsProbabilityMeasure (μ.map (relabel e)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_relabel e).aemeasurable).mpr inferInstance
  refine le_antisymm prob_le_one ?_
  rw [← hX]
  refine (measure_mono fun x hx => ?_).trans
    (Measure.le_map_apply (measurable_relabel e).aemeasurable _)
  exact ⟨x, hx, rfl⟩

variable [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology A] [DiscreteTopology B]

omit [Group G] [MeasurableSpace A] [MeasurableSpace B] [Countable A] [Countable B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B] [DiscreteTopology A] in
theorem isClosed_relabel_image {X : Set (G → A)} (hX : IsClosed X) :
    IsClosed (relabel e '' X) := by
  have h : relabel e '' X = relabel (G := G) e.symm ⁻¹' X := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : relabel e.symm (relabel e y) = y := by
        funext g
        simp [relabel]
      simpa [Set.mem_preimage, this] using hy
    · intro hx
      refine ⟨relabel e.symm x, hx, ?_⟩
      funext g
      simp [relabel]
  rw [h]
  exact hX.preimage (continuous_pi fun g =>
    continuous_of_discreteTopology.comp (continuous_apply g))

end B0175

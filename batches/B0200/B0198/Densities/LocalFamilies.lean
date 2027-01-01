module

public import B0198.Densities.Averages
public import B0198.Corollaries
public import B0198.Arithmetic.RayLimit

public section

noncomputable section

namespace B0198.Twists

open B0198.Arithmetic Filter Topology Finset
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem card_filter_congr {s : Finset (SquareClass F)} {p q : SquareClass F → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ a, p a ↔ q a) :
    (s.filter p).card = (s.filter q).card :=
  congrArg card (filter_congr fun a _ => h a)

theorem twistCount_eq (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (X : ℕ)
    [DecidablePred fun a => localize S a ∈ Ω] :
    twistCount S Ω X = ((sampleSet Set.univ X).filter fun a => localize S a ∈ Ω).card := by
  unfold twistCount
  congr 1
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp [mem_sampleSet])

theorem sampleSet_localFamily (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (X : ℕ) :
    (sampleSet (localFamily S Ω) X).card =
      ((sampleSet Set.univ X).filter fun a => localize S a ∈ Ω).card := by
  rw [← sampleSet_inter]
  exact card_filter_congr fun a => Iff.rfl

theorem mass_localFamily (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S))
    (P : LocalClasses S → Prop) (X : ℕ) :
    mass (localFamily S Ω) (fun a => P (localize S a)) X =
      twistCount S (Ω ∩ {ξ | P ξ}) X / twistCount S Ω X := by
  rw [mass_eq, twistCount_eq, twistCount_eq, sampleSet_localFamily, ← sampleSet_inter,
    filter_filter]
  congr 2

theorem twistCount_sum (S : Finset (PrimeIdeal F)) (Ω : Set (LocalClasses S)) (X : ℕ)
    {Θ : Set (LocalClasses S)} (hΘ : Θ.Finite) (hsub : Θ ⊆ Ω) :
    twistCount S Θ X = ∑ ξ ∈ hΘ.toFinset, twistCount S (Ω ∩ {ξ}) X := by
  rw [twistCount_eq]
  rw [card_eq_sum_card_fiberwise (f := fun a => localize S a) (t := hΘ.toFinset)
    (fun a ha => by simpa using (mem_filter.mp ha).2)]
  push_cast
  refine sum_congr rfl fun ξ hξ => ?_
  have hξ' : ξ ∈ Θ := by simpa using hξ
  rw [twistCount_eq, filter_filter]
  congr 1
  refine card_filter_congr fun a => ?_
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by rw [h]; exact hsub hξ', h⟩
  · rintro ⟨_, h⟩
    exact ⟨by rw [h]; exact hξ', h⟩

theorem localFamilyMass : LocalFamilyMass := by
  intro F _ _ S Ω hΩ
  obtain ⟨-, h⟩ := localMass F
  obtain ⟨hfinite, h⟩ := h S
  have : Finite (LocalClasses S) := hfinite
  obtain ⟨⟨c, hc, hlim⟩, hpt⟩ := h Ω hΩ
  refine ⟨⟨c / 2, by positivity, ?_⟩, fun P => ?_⟩
  · filter_upwards [(tendsto_order.1 hlim).1 (c / 2) (by linarith)] with X hX
    rw [mass_univ_eq, sampleSet_localFamily]
    rw [twistCount_eq, twistCount_eq] at hX
    have huniv : ((sampleSet (Set.univ : Set (SquareClass F)) X).filter fun a =>
        localize S a ∈ (Set.univ : Set (LocalClasses S))).card =
          (sampleSet (Set.univ : Set (SquareClass F)) X).card :=
      congrArg card (filter_true_of_mem fun a _ => Set.mem_univ _)
    rw [huniv] at hX
    exact hX.le
  · have hΘ : (Ω ∩ {ξ | P ξ}).Finite := Set.toFinite _
    have hsum : mass (localFamily S Ω) (fun a => P (localize S a)) =
        fun X => ∑ ξ ∈ hΘ.toFinset, twistCount S (Ω ∩ {ξ}) X / twistCount S Ω X := by
      funext X
      rw [mass_localFamily, ← sum_div,
        twistCount_sum S Ω X hΘ Set.inter_subset_left]
    rw [hsum]
    have hlimit := tendsto_finsetSum hΘ.toFinset fun ξ _ => hpt ξ
    convert hlimit using 2
    unfold localProbability
    rw [← sum_div]
    congr 1
    · rw [finsum_mem_eq_finite_toFinset_sum _ hΘ]
      refine sum_congr rfl fun ξ hξ => ?_
      have : ξ ∈ Ω := (by simpa using hξ : ξ ∈ Ω ∩ {ξ | P ξ}).1
      rw [Set.indicator_of_mem this]
    · rw [finsum_mem_def]

end B0198.Twists

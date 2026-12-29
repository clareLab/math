module

public import HNS.Complete
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Partition.Finpartition

/-!
# Expander cores inside the parts of a Kun partition

Given a partition whose parts expand at rate `γ` for subsets of at most half
their size, each part gets a core (empty for a discarded part) such that

* every core expands at rate `γ / 4` through its internal edges;
* the points outside all cores number at most `10 / γ` times the total boundary
  of the parts;
* the total boundary of the cores is at most three times that of the parts.
-/

@[expose] public section

namespace HNS

open Finset

variable {W ι : Type*} [Fintype ι] [DecidableEq W]

/-- The boundary of the core left after removing `V ⊆ C`. -/
theorem bdry_sdiff_le (σ : ι → Equiv.Perm W) {V C : Finset W} (hVC : V ⊆ C) :
    bdry σ (C \ V) ≤ outEdges σ V C + 2 * bdry σ C := by
  have h1 := bdry_le_outEdges_add σ (Finset.sdiff_subset (s := C) (t := V))
  have h2 := outEdges_sdiff_le σ hVC
  omega

/-- Each expanding part has a core, possibly empty. -/
theorem exists_core_of_part (σ : ι → Equiv.Perm W) (C : Finset W) {γ : ℝ} (hγ : 0 < γ)
    (hexp : ∀ E : Finset W, E ⊆ C → 2 * E.card ≤ C.card → γ * E.card ≤ bdry σ E) :
    ∃ K : Finset W, K ⊆ C ∧
      (∀ U : Finset W, U ⊆ K → 2 * U.card ≤ K.card →
        γ * U.card ≤ 4 * (outEdges σ U K : ℝ)) ∧
      γ * ((C.card : ℝ) - K.card) ≤ 10 * (bdry σ C : ℝ) ∧
      (bdry σ K : ℝ) ≤ 3 * (bdry σ C : ℝ) := by
  have hm0 : (0 : ℝ) ≤ bdry σ C := by positivity
  by_cases hm : 8 * (bdry σ C : ℝ) ≤ γ * C.card
  · obtain ⟨V, hVC, hVsize, hVout, hclean⟩ := exists_pruned_core σ C hγ hexp hm
    refine ⟨C \ V, Finset.sdiff_subset, hclean, ?_, ?_⟩
    · have hc : ((C \ V).card : ℝ) = C.card - V.card := by
        have := Finset.card_sdiff_add_card_eq_card hVC
        have h' : ((C \ V).card : ℝ) + (V.card : ℝ) = C.card := by exact_mod_cast this
        linarith
      rw [hc]
      have e : γ * ((C.card : ℝ) - ((C.card : ℝ) - V.card)) = γ * V.card := by ring
      rw [e]
      linarith
    · have h' : (bdry σ (C \ V) : ℝ) ≤ outEdges σ V C + 2 * bdry σ C := by
        exact_mod_cast bdry_sdiff_le σ hVC
      linarith
  · rw [not_le] at hm
    refine ⟨∅, Finset.empty_subset C, ?_, ?_, ?_⟩
    · intro U hU _
      rw [Finset.subset_empty] at hU
      subst hU
      simp [outEdges]
    · simp only [Finset.card_empty, Nat.cast_zero, sub_zero]
      linarith
    · have h0 : bdry σ (∅ : Finset W) = 0 := by simp [bdry]
      rw [h0]
      push_cast
      linarith

/-- **Cores of a Kun partition.** -/
theorem exists_cores [Fintype W] (σ : ι → Equiv.Perm W) (Q : Finpartition (univ : Finset W))
    {γ : ℝ} (hγ : 0 < γ)
    (hexp : ∀ C ∈ Q.parts, ∀ E : Finset W, E ⊆ C → 2 * E.card ≤ C.card →
      γ * E.card ≤ bdry σ E) :
    ∃ K : Finset W → Finset W,
      (∀ C ∈ Q.parts, K C ⊆ C) ∧
      (∀ C ∈ Q.parts, ∀ U : Finset W, U ⊆ K C → 2 * U.card ≤ (K C).card →
        γ * U.card ≤ 4 * (outEdges σ U (K C) : ℝ)) ∧
      γ * ∑ C ∈ Q.parts, ((C.card : ℝ) - (K C).card) ≤
        10 * ∑ C ∈ Q.parts, (bdry σ C : ℝ) ∧
      ∑ C ∈ Q.parts, (bdry σ (K C) : ℝ) ≤ 3 * ∑ C ∈ Q.parts, (bdry σ C : ℝ) := by
  classical
  have h : ∀ C : Finset W, ∃ K : Finset W, C ∈ Q.parts →
      (K ⊆ C ∧
        (∀ U : Finset W, U ⊆ K → 2 * U.card ≤ K.card →
          γ * U.card ≤ 4 * (outEdges σ U K : ℝ)) ∧
        γ * ((C.card : ℝ) - K.card) ≤ 10 * (bdry σ C : ℝ) ∧
        (bdry σ K : ℝ) ≤ 3 * (bdry σ C : ℝ)) := by
    intro C
    by_cases hC : C ∈ Q.parts
    · obtain ⟨K, h1, h2, h3, h4⟩ := exists_core_of_part σ C hγ (hexp C hC)
      exact ⟨K, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hC⟩
  choose K hK using h
  refine ⟨K, fun C hC ↦ (hK C hC).1, fun C hC ↦ (hK C hC).2.1, ?_, ?_⟩
  · rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun C hC ↦ (hK C hC).2.2.1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun C hC ↦ (hK C hC).2.2.2

end HNS

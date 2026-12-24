module

public import B0086.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0086

universe u v w

namespace DecisionTree

open MvPolynomial

variable {σ : Type u} {K : Type v} {O : Type w} [Field K]

theorem interpolation (T : DecisionTree σ K O) :
    ∀ (m : ℕ) (S : Finset (σ → K)), Set.InjOn T.output S → (∀ s ∈ S, T.cost s ≤ m) →
      ∀ f : (σ → K) → K, ∃ P : MvPolynomial σ K, P.totalDegree ≤ m ∧
        ∀ s ∈ S, eval s P = f s := by
  classical
  induction T with
  | leaf o =>
    intro m S hinj _ f
    rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
    · exact ⟨0, by simp, by simp⟩
    · refine ⟨C (f s₀), by simp, fun s hs => ?_⟩
      have : s = s₀ := hinj (Finset.mem_coe.2 hs) (Finset.mem_coe.2 hs₀) rfl
      simp [this]
  | node P t₀ t₁ ih₀ ih₁ =>
    intro m S hinj hcost f
    have hinj₀ : Set.InjOn t₀.output (S.filter fun s => eval s P = 0 : Finset _) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      refine hinj ha.1 hb.1 ?_
      rw [output_node_of_eq ha.2, output_node_of_eq hb.2, hab]
    have hcost₀ : ∀ s ∈ S.filter fun s => eval s P = 0, t₀.cost s ≤ m := by
      intro s hs
      rw [Finset.mem_filter] at hs
      have := hcost s hs.1
      rwa [cost_node_of_eq hs.2] at this
    obtain ⟨A, hA, hAS⟩ := ih₀ m _ hinj₀ hcost₀ f
    rcases (S.filter fun s => eval s P ≠ 0).eq_empty_or_nonempty with h₁ | ⟨s₁, hs₁⟩
    · refine ⟨A, hA, fun s hs => ?_⟩
      have h0 : eval s P = 0 := not_not.1 (Finset.filter_eq_empty_iff.1 h₁ hs)
      exact hAS s (Finset.mem_filter.2 ⟨hs, h0⟩)
    · rw [Finset.mem_filter] at hs₁
      have hdeg : P.totalDegree ≤ m := by
        have := hcost s₁ hs₁.1
        rw [cost_node_of_ne hs₁.2] at this
        omega
      have hinj₁ : Set.InjOn t₁.output (S.filter fun s => eval s P ≠ 0 : Finset _) := by
        intro a ha b hb hab
        simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
        refine hinj ha.1 hb.1 ?_
        rw [output_node_of_ne ha.2, output_node_of_ne hb.2, hab]
      have hcost₁ : ∀ s ∈ S.filter fun s => eval s P ≠ 0, t₁.cost s ≤ m - P.totalDegree := by
        intro s hs
        rw [Finset.mem_filter] at hs
        have := hcost s hs.1
        rw [cost_node_of_ne hs.2] at this
        omega
      obtain ⟨B, hB, hBS⟩ :=
        ih₁ (m - P.totalDegree) _ hinj₁ hcost₁ fun s => (f s - eval s A) / eval s P
      refine ⟨A + P * B, ?_, fun s hs => ?_⟩
      · calc (A + P * B).totalDegree ≤ max A.totalDegree (P * B).totalDegree :=
              totalDegree_add _ _
          _ ≤ m := max_le hA ((totalDegree_mul _ _).trans (by omega))
      · by_cases h : eval s P = 0
        · rw [map_add, map_mul, h, zero_mul, add_zero]
          exact hAS s (Finset.mem_filter.2 ⟨hs, h⟩)
        · rw [map_add, map_mul, hBS s (Finset.mem_filter.2 ⟨hs, h⟩)]
          field_simp
          ring

end DecisionTree

end B0086

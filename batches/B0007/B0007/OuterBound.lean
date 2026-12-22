module

public import B0007.MinimalCore

@[expose] public section

namespace B0007
open Statements Finset

def innerShortClauses (V : Finset ℕ) (K : Finset Clause) (r : ℕ) :=
  K.filter fun c => (inner V c).length ≤ r

variable {f : CNF} {V : Finset ℕ} {a : Assignment} {K : Finset Clause} {d : ℕ}

theorem card_outerVars_le_sum (sub : ∀ c ∈ K, c ∈ f) (width : Width f d) :
    (outerVars V K).card ≤ ∑ c ∈ K, (d - (inner V c).length) := by
  apply Finset.card_biUnion_le.trans
  apply sum_le_sum
  intro c hc
  unfold outer
  apply List.toFinset_card_le _ |>.trans
  rw [List.length_map]
  have := width c (sub c hc)
  have := List.length_eq_length_filter_add (l := c) fun l => decide (l.1 ∈ V)
  simp only [inner, decide_not] at this ⊢
  omega

end B0007

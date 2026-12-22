module

public import B0012.Obstruction

@[expose] public section

namespace B0012
open Statements Finset

def shortClauses (V : Finset ℕ) (K : Finset Clause) (r : ℕ) :=
  K.filter fun c => (inner V c).length ≤ r

variable {f : CNF} {V : Finset ℕ} {a : Assignment} {K : Finset Clause} {d : ℕ}

theorem split_length (V : Finset ℕ) (c : Clause) :
    (c.filter fun l => decide (l.1 ∉ V)).length + (inner V c).length = c.length := by
  unfold inner
  induction c with
  | nil => rfl
  | cons l c ih =>
    by_cases h : l.1 ∈ V <;> simp [h] at ih ⊢ <;> omega

theorem card_outsideVars_le_sum (sub : ∀ c ∈ K, c ∈ f) (width : Width f d) :
    (outsideVars V K).card ≤ ∑ c ∈ K, (d - (inner V c).length) := by
  apply Finset.card_biUnion_le.trans
  apply sum_le_sum
  intro c hc
  unfold outer
  apply List.toFinset_card_le _ |>.trans
  rw [List.length_map]
  have := width c (sub c hc)
  have := split_length V c
  omega

end B0012

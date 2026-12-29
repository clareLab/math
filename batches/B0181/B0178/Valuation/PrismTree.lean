module

public import B0178.Configuration.PrismTree
public import B0178.Valuation.Bounds
public import B0178.Valuation.Multiplication

@[expose] public section

noncomputable section

namespace B0178

open PrismPoint

variable {N l : ℕ} {R : Type} [AddCommGroup R] [LinearOrder R]
  {ν : Finset (PrismPoint N l) → R}

omit [LinearOrder R] in
theorem prismBound_eq_of_weight_eq_zero {x : PrismPoint N l}
    (hx : OnPencil .X x) (h : prismWeight ν x = 0) : prismBound ν x = ν {x, B, A} := by
  rw [prismWeight, sub_eq_zero, prismDifference] at h
  rw [prismBound_X hx, ← h, triple_swap₁₂ P B x, triple_swap₁₂ x B A, triple_swap₂₃ B x A]
  abel

theorem onPencil_xVertex (c : Fin 2) (i : Fin (prismSize N)) :
    OnPencil .X (xVertex c i : PrismPoint N l) := by
  unfold xVertex
  split_ifs <;> exact ⟨trivial, by simp⟩

theorem onPencil_edge_Y (c : Fin 2) (i : Fin (prismSize N)) (hi : i.val % 2 = 0) :
    OnPencil .Y (edge c i : PrismPoint N l) := ⟨hi, by simp⟩

theorem onPencil_edge_Z (c : Fin 2) (i : Fin (prismSize N)) (hi : i.val % 2 = 1) :
    OnPencil .Z (edge c i : PrismPoint N l) := ⟨hi, by simp⟩

variable [IsOrderedAddMonoid R]

theorem prismBound_vertex (hν : IsMatroidValuation (prismMatroid N l) ν)
    (c : Fin 2) (i : Fin (prismSize N)) :
    (HasPrismBound ν (xVertex c i) → HasPrismBound ν (edge c i) →
      HasPrismBound ν (edge c (prismPrev i))) ∧
    (HasPrismBound ν (edge c (prismPrev i)) → HasPrismBound ν (edge c i) →
      HasPrismBound ν (xVertex c i)) := by
  have hp := parity_prismPrev i
  have hx := onPencil_xVertex (l := l) c i
  by_cases hi : i.val % 2 = 0
  · have h := prismBound_transversal hν hx (onPencil_edge_Y c i hi)
      (onPencil_edge_Z c (prismPrev i) (by omega)) (.vertex c i) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])
    exact ⟨h.2.2, fun hz hy => h.1 hy hz⟩
  · have h := prismBound_transversal hν hx (onPencil_edge_Y c (prismPrev i) (by omega))
      (onPencil_edge_Z c i (by omega)) (.vertex c i) (by simp [PrismLine.Mem])
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])
    exact ⟨h.2.1, h.1⟩

theorem prismBound_edges_rungs (hν : IsMatroidValuation (prismMatroid N l) ν) (hl : 2 ≤ l) :
    (∀ c i, HasPrismBound ν (edge c i)) ∧ ∀ i, HasPrismBound ν (rung i) := by
  have h₀ : HasPrismBound ν Z0 := fun h =>
    (prismMatroid_not_isBase (a := Z0) (b := B) (c := A) .AB trivial trivial trivial h).elim
  apply prism_tree_induction
  · exact fun h => (prismMatroid_not_isBase (a := A) (b := B) (c := A) .AB trivial
      trivial trivial h).elim
  · exact fun _ => (prismBound_eq_of_weight_eq_zero (x := X1) (ν := ν) ⟨trivial, by simp⟩
      (by simp [prismWeight])).le
  · intro q _
    exact (prismBound_eq_of_weight_eq_zero
      ⟨(isLinePoint_ofParam q).mem_X, by simp⟩ (prismWeight_ofParam hν hl q)).le
  · intro c hb
    have h := prismBound_transversal hν (x := base c) (z := Z0) ⟨trivial, by simp⟩
      (onPencil_edge_Y c (prismZero N) rfl) ⟨trivial, by simp⟩ (.transfer c)
      (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem]) (by simp [PrismLine.Mem])
    exact h.2.1 hb h₀
  · exact fun c i => (prismBound_vertex hν c i).1
  · exact fun c i => (prismBound_vertex hν c i).2

end B0178

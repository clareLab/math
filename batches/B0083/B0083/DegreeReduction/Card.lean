module

public import B0083.DegreeReduction.Basic

@[expose] public section

namespace B0083

open B0073 B0073.Network

namespace Network

open Classical

noncomputable section

variable {N : Network}

theorem card_edge_le (hN : N.IsSimple) : Fintype.card N.E ≤ Fintype.card N.V ^ 2 := by
  have h := Fintype.card_le_of_injective N.ends (fun e f h => hN.2 e f (Or.inl h))
  rw [Fintype.card_prod] at h
  rw [sq]
  exact h

theorem card_degreeReduction_le (hN : N.IsSimple) :
    Fintype.card (degreeReduction N).V ≤ 11 * Fintype.card N.V ^ 4 := by
  have hDart : Fintype.card (Dart N) = Fintype.card N.E * 2 := by
    rw [Fintype.card_prod, Fintype.card_bool]
  have hDc : dartCount N = Fintype.card N.E * 2 := hDart
  have h1 : Fintype.card (degreeReduction N).V ≤ Fintype.card N.V + Fintype.card N.E * 2 +
      Fintype.card N.E * 2 * (Fintype.card N.E * 2 * 2) := by
    show Fintype.card (DegreeReductionVertex N) ≤ _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, hDc]
    have a := Fintype.card_le_of_injective (Subtype.val : {v : N.V // IsTerminal N v} → N.V)
      Subtype.val_injective
    have b := Fintype.card_le_of_injective (Subtype.val : NonterminalDart N → Dart N)
      Subtype.val_injective
    rw [hDart] at b
    have c := Nat.mul_le_mul_right (Fintype.card N.E * 2 * 2) b
    linarith
  have he := card_edge_le hN
  set a := Fintype.card N.V
  set e := Fintype.card N.E
  have ha1 : a ≤ a ^ 4 := Nat.le_self_pow (by norm_num) a
  have ha2 : a ^ 2 ≤ a ^ 4 := (Nat.le_self_pow (n := 2) (by norm_num) (a ^ 2)).trans_eq (by ring)
  have he2 : e * e ≤ a ^ 2 * a ^ 2 := Nat.mul_le_mul he he
  have h4 : a ^ 2 * a ^ 2 = a ^ 4 := by ring
  nlinarith

theorem card_le_card_degreeReduction (hedge : ∀ v, ∃ e, (N.ends e).1 = v ∨ (N.ends e).2 = v) :
    Fintype.card N.V ≤ Fintype.card (degreeReduction N).V := by
  refine Fintype.card_le_of_surjective (contractVertex N : DegreeReductionVertex N → N.V) ?_
  intro v
  by_cases hv : IsTerminal N v
  · exact ⟨.inl ⟨v, hv⟩, rfl⟩
  · obtain ⟨e, h | h⟩ := hedge v
    · have h' : tail N (e, true) = v := (tail_true e).trans h
      exact ⟨.inr (.inl ⟨(e, true), h' ▸ hv⟩), h'⟩
    · have h' : tail N (e, false) = v := (tail_false e).trans h
      exact ⟨.inr (.inl ⟨(e, false), h' ▸ hv⟩), h'⟩

end

end Network

end B0083

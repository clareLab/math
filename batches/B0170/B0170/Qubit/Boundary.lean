module

public import B0047.Five.Boundary
public import B0170.Qubit.Entropy

@[expose] public section

namespace B0170

open B0047

def starEdges (c d : ℕ) : List ((Site5 ⊕ Party5) × (Site5 ⊕ Party5) × ℕ) :=
  [(.inl .a, .inr .A, c), (.inl .b, .inr .B, c), (.inl .c, .inr .C, c),
    (.inl .d, .inr .D, c), (.inl .e, .inr .E, c), (.inl .f, .inr .F, c),
    (.inl .g, .inr .A, d), (.inl .g, .inr .B, d), (.inl .g, .inr .C, d),
    (.inl .g, .inr .D, d), (.inl .g, .inr .E, d), (.inl .g, .inr .F, d)]

theorem starWeight_eq_edgeSum : starWeight 40 (1 / 10) = edgeSum (starEdges 400 1) 10 := by
  funext u v
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [starWeight, edgeSum, edgeW, starEdges, Party5.site]

def b5star (S : Finset Party5) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun W : Finset Site5 =>
    cutList (starEdges 400 1) (W.disjSum S) + 10 * h5Nat W

theorem b5star_eq_b5 : ∀ S : Finset Party5, b5star S = b5 S := by
  decide +kernel

theorem bulkBase4_state152_eq_bulk5 (U : Finset Site5) :
    bulkBase4 (fun r : Reg152 => place5 r.1 r.2.1) state152 U = bulk5 U := by
  rw [bulkBase4_state152, bulk5_eq]

theorem minGeneralizedEntropy_star_state152 :
    minGeneralizedEntropy (starWeight 40 (1 / 10))
      (bulkBase4 (fun r : Reg152 => place5 r.1 r.2.1) state152) = boundary5 := by
  funext S
  have h : ∀ W : Finset Site5, cutWeight (starWeight 40 (1 / 10)) (W.disjSum S) +
      bulkBase4 (fun r : Reg152 => place5 r.1 r.2.1) state152 W =
      ((cutList (starEdges 400 1) (W.disjSum S) + 10 * h5Nat W : ℕ) : ℝ) / 10 := by
    intro W
    rw [starWeight_eq_edgeSum, cutWeight_edgeSum, bulkBase4_state152]
    push_cast
    ring
  unfold minGeneralizedEntropy
  simp only [h]
  rw [inf'_natCast_div _ (by norm_num), boundary5_eq, ← b5star_eq_b5]
  rfl

end B0170

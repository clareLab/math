module

public import B0079.Biaffine.Main
public import B0079.Schedule.Oriented

@[expose] public section

namespace B0079

open B0073

noncomputable section

theorem exists_base_network (p : ℕ) [Fact p.Prime] :
    ∃ D : Network, D.IsSimple ∧ (∀ e, D.cap e = 1) ∧ Fintype.card D.E < 4 * Fintype.card D.S ∧
      (∀ (m : ℕ) (c : Fin (m + 1) → D.E ⊕ D.S) (v : Fin (m + 1) → D.V),
        IsCycle D.augmentedEnds c v → 6 ≤ m + 1) ∧
      ∃ C : List (D.Transmission (GaloisField p 14) (D.S × Fin 1)), D.IsLinearCode Prod.fst C ∧
        (C.map Network.Transmission.edge).Nodup ∧ ∀ t ∈ C, t.forward = true := by
  have hp : p.Prime := Fact.out
  have : Finite (GaloisField p 14) := Module.finite_of_finite (ZMod p)
  let : Fintype (GaloisField p 14) := Fintype.ofFinite _
  let : DecidableEq (GaloisField p 14) := Classical.decEq _
  have : CharP (GaloisField p 14) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (GaloisField p 14)).injective p
  have hK := isFrobeniusSquare_galoisField p
  have h128 : 128 ≤ p ^ 7 :=
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ p ^ 7 := Nat.pow_le_pow_left hp.two_le 7
  have hs : 2 ≤ p ^ 7 := by omega
  let lab : Fin (p ^ 7 * p ^ 7) ≃ GaloisField p 14 :=
    (Fintype.equivFinOfCardEq hK.card_eq).symm
  let C := biaffineCode _ (p ^ 7) lab hs hK
  refine ⟨oriented C, isSimple_oriented C, fun _ => rfl, ?_, oriented_cycle C
    (augmentedGirthAtLeast_six _ (p ^ 7) lab hK hs), forwardCode C, isLinearCode_forwardCode C,
    nodup_forwardCode C, forward_forwardCode C⟩
  rw [card_edges_oriented]
  exact card_edgeSet_lt _ (p ^ 7) lab h128 hs hK.card_eq

end

end B0079

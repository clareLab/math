module

public import B0017.PlaneModel

@[expose] public section

namespace B0017.Threshold
open B0017.Statements
open Finset
noncomputable section

variable {K : Type} [Field K] [Fintype K] {keep : Label → Bool} {v : Label → Triple K}

omit [Fintype K] in
private theorem first_card :
    Nat.card {x : Triple K // x.1 = 0} = Nat.card K ^ 2 := by
  let e : {x : Triple K // x.1 = 0} ≃ K × K :=
    ⟨fun x => x.val.2, fun y => ⟨(0, y), rfl⟩,
      fun x => Subtype.ext (Prod.ext x.property.symm rfl), fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, sq]

omit [Fintype K] in
private theorem pair_card :
    Nat.card {x : Triple K // x.1 = 0 ∧ x.2.1 = 0} = Nat.card K := by
  let e : {x : Triple K // x.1 = 0 ∧ x.2.1 = 0} ≃ K :=
    ⟨fun x => x.val.2.2, fun y => ⟨(0, 0, y), rfl, rfl⟩, fun x =>
      Subtype.ext (Prod.ext x.property.1.symm (Prod.ext x.property.2.symm rfl)), fun _ => rfl⟩
  exact Nat.card_congr e

theorem Model.one (ok : Model keep v) (i : Label) : Nat.card ↥(zeros v i) = Nat.card K ^ 2 := by
  obtain ⟨j, hj⟩ := (show ∀ x : Label, ∃ y : Label, x ≠ y by decide +kernel) i
  obtain ⟨k, d⟩ := ok.basis hj
  rw [← first_card]
  exact Nat.card_congr ((Equiv.ofBijective _ (coords d)).subtypeEquiv
    (fun x => mem_zeros v i x))

theorem Model.pair (ok : Model keep v) {i j : Label} (ne : i ≠ j) :
    Nat.card ↥(zeros v i ⊓ zeros v j) = Nat.card K := by
  obtain ⟨k, d⟩ := ok.basis ne
  exact (Nat.card_congr ((Equiv.ofBijective _ (coords d)).subtypeEquiv
    (p := fun x => x ∈ zeros v i ⊓ zeros v j) (q := fun x => x.1 = 0 ∧ x.2.1 = 0)
    (fun x => (AddSubgroup.mem_inf).trans (and_congr (mem_zeros v i x) (mem_zeros v j x))))).trans
    pair_card

theorem Model.size (ok : Model keep v) {s : Finset Label} {i j : Label}
    (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
    Nat.card ↥(s.inf (zeros v)) =
      if ∀ k ∈ s, Accept keep i j k then Nat.card K else 1 := by
  split
  · next accept =>
    have eq : s.inf (zeros v) = zeros v i ⊓ zeros v j := by
      ext x
      rw [mem_meet, AddSubgroup.mem_inf]
      exact ⟨fun h => ⟨h i hi, h j hj⟩, fun h k hk => ok.follows ne (accept k hk) h.1 h.2⟩
    rw [eq, ok.pair ne]
  · next h =>
    push Not at h
    obtain ⟨k, hk, off⟩ := h
    have zero (x : ↥(s.inf (zeros v))) : x.val = 0 := by
      have all := (mem_meet _ _ _).mp x.property
      exact collapse (mt (ok i j ne k).mp off) ((mem_zeros _ _ _).mp (all i hi))
        ((mem_zeros _ _ _).mp (all j hj)) ((mem_zeros _ _ _).mp (all k hk))
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext ((zero x).trans (zero y).symm)⟩, inferInstance⟩

end
end B0017.Threshold

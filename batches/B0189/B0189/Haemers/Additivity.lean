module

public import B0189.Haemers.DisjointUnion

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open scoped Kronecker

theorem fractionalHaemersBound_disjointUnion_le (K : Type) [Field K] (G H : Graph) :
    fractionalHaemersBound K (disjointUnion G H) ≤
      fractionalHaemersBound K G + fractionalHaemersBound K H := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (fractionalHaemersValues_nonempty K G) ?_
  rintro _ ⟨s, hs, M, hM, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (fractionalHaemersValues_nonempty K H) ?_
  rintro _ ⟨t, ht, N, hN, rfl⟩
  rw [sub_le_iff_le_add']
  obtain ⟨X, Y, h, ho⟩ := exists_factorization_of_fit hM
  obtain ⟨Z, W, h', ho'⟩ := exists_factorization_of_fit hN
  let e : (Fin G.n ⊕ Fin H.n) ≃ Fin (disjointUnion G H).n := Fintype.equivFin _
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  let L : Fin G.n ⊕ Fin H.n →
      Matrix (Fin s × Fin t) ((Fin M.rank × Fin t) ⊕ (Fin s × Fin N.rank)) K :=
    Sum.elim (fun v => fromCols (X v ⊗ₖ 1) 0) (fun w => fromCols 0 (1 ⊗ₖ Z w))
  let R : Fin G.n ⊕ Fin H.n →
      Matrix ((Fin M.rank × Fin t) ⊕ (Fin s × Fin N.rank)) (Fin s × Fin t) K :=
    Sum.elim (fun v => fromRows (Y v ⊗ₖ 1) 0) (fun w => fromRows 0 (1 ⊗ₖ W w))
  have hL : ∀ i, L i * R i = 1 := by
    rintro (v | w) <;> simp [L, R, fromCols_mul_fromRows, ← mul_kronecker_mul, h, h']
  have hR : ∀ i j, ¬ sumRel G H i j → L i * R j = 0 := by
    rintro (v | w) (v' | w') hij
    · simp [L, R, fromCols_mul_fromRows, ← mul_kronecker_mul, ho v v' hij]
    · simp [L, R, fromCols_mul_fromRows]
    · simp [L, R, fromCols_mul_fromRows]
    · simp [L, R, fromCols_mul_fromRows, ← mul_kronecker_mul, ho' w w' hij]
  have hle := fractionalHaemersBound_le_of_matrices (G := disjointUnion G H)
    (fun i => L (e.symm i)) (fun i => R (e.symm i)) (fun i => hL _) (fun i j => hR _ _)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
    at hle
  refine hle.trans_eq ?_
  field_simp

theorem fractionalHaemersBound_disjointUnion (K : Type) [Field K] (G H : Graph) :
    fractionalHaemersBound K (disjointUnion G H) =
      fractionalHaemersBound K G + fractionalHaemersBound K H :=
  le_antisymm (fractionalHaemersBound_disjointUnion_le K G H)
    (fractionalHaemersBound_le_disjointUnion K G H)

end B0189

end

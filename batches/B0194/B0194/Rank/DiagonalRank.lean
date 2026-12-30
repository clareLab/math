module

public import B0194.Rank.PositivePrimitive
public import Mathlib.Data.Matrix.Block

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix
open scoped Classical

universe u v w

def sigmaSplit {I : Type u} (a : I) (J : I → Type v) :
    (J a ⊕ Σ i : {i // i ≠ a}, J i) ≃ Σ i, J i :=
  Equiv.ofBijective (Sum.elim (Sigma.mk a) (fun p => ⟨p.1.val, p.2⟩)) (by
    constructor
    · rintro (x | ⟨⟨b, hb⟩, x⟩) (y | ⟨⟨c, hc⟩, y⟩) h
      · exact congrArg Sum.inl (sigma_mk_injective h)
      · exact (hc (congrArg Sigma.fst h.symm)).elim
      · exact (hb (congrArg Sigma.fst h)).elim
      · change Sigma.mk b x = Sigma.mk c y at h
        cases h
        rfl
    · rintro ⟨i, x⟩
      by_cases h : i = a
      · subst i
        exact ⟨Sum.inl x, rfl⟩
      · exact ⟨Sum.inr ⟨⟨i, h⟩, x⟩, rfl⟩)

variable {R : Type*} [Ring R] (p : SylvesterRank R) {I : Type u} [Fintype I]

theorem rankOf_blockDiagonal' {J : I → Type v} {K : I → Type w}
    [∀ i, Fintype (J i)] [∀ i, Fintype (K i)] (A : ∀ i, Matrix (J i) (K i) R) :
    p.rankOf (blockDiagonal' A) = ∑ i, p.rankOf (A i) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    cases isEmpty_or_nonempty I with
    | inl he =>
      have hz : blockDiagonal' A = 0 := Matrix.ext fun i _ => isEmptyElim i.fst
      rw [hz, Fintype.sum_empty]
      exact p.rank_zero _ _
    | inr he =>
      obtain ⟨a⟩ := he
      let S := {i : I // i ≠ a}
      let B : ∀ i : S, Matrix (J i) (K i) R := fun i => A i
      have hb : (blockDiagonal' A).submatrix (sigmaSplit a J) (sigmaSplit a K) =
          fromBlocks (A a) 0 0 (blockDiagonal' B) := by
        ext (x | ⟨i, x⟩) (y | ⟨j, y⟩)
        · exact blockDiagonal'_apply_eq A a x y
        · exact blockDiagonal'_apply_ne A _ _ (Ne.symm j.property)
        · exact blockDiagonal'_apply_ne A _ _ i.property
        · change blockDiagonal' A ⟨i.val, x⟩ ⟨j.val, y⟩ = blockDiagonal' B ⟨i, x⟩ ⟨j, y⟩
          by_cases h : i = j
          · subst j
            rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
          · rw [blockDiagonal'_apply_ne _ _ _ (mt Subtype.ext h), blockDiagonal'_apply_ne _ _ _ h]
      let e : Unit ⊕ S ≃ I :=
        Equiv.ofBijective (Sum.elim (fun _ => a) Subtype.val) (by
          constructor
          · rintro (_ | b) (_ | c) h
            · exact congrArg Sum.inl (Subsingleton.elim _ _)
            · exact (c.property h.symm).elim
            · exact (b.property h).elim
            · exact congrArg Sum.inr (Subtype.ext h)
          · intro b
            by_cases h : b = a
            · exact ⟨Sum.inl (), h.symm⟩
            · exact ⟨Sum.inr ⟨b, h⟩, rfl⟩)
      have hs : Fintype.card S < n := by
        have h := (Fintype.card_congr e).trans hn
        rw [Fintype.card_sum, Fintype.card_unit] at h
        omega
      have ht : p.rankOf (blockDiagonal' B) = ∑ i, p.rankOf (B i) := by
        convert ih _ hs (I := S) (J := fun i => J i.val) (K := fun i => K i.val) B rfl using 1
        congr!
      rw [← p.rankOf_submatrix_equiv _ (sigmaSplit a J) (sigmaSplit a K), hb,
        rankOf_fromBlocks_diagonal, ht]
      rw [← Equiv.sum_comp e (fun i => p.rankOf (A i)), Fintype.sum_sum_type,
        Fintype.sum_unique (fun i : Unit => p.rankOf (A (e (Sum.inl i))))]
      rfl

end B0194.SylvesterRank

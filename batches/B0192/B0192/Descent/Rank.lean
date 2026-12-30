module

public import B0192.GraphRing.Restriction
public import B0192.Fraction.Universal

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {N : Subgroup G} {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}

theorem exists_hughesFree_of_graphCombination (h : GraphCombination.{u})
    (hN : IsLocallyIndicable N) (hi : ∀ v, X.IsLinnell _ (i v)) :
    ∃ B : DivRep (X.sub N), X.IsHughesFree N B ∧
      ∀ (U : DivRep (X.treeRing T i)) (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.sub N)),
        rightRank (A.map fun x => U.map (X.treeRingOf T i x)) ≤ rightRank (A.map B.map) := by
  let Y := X.restrict N
  let S := T.restrict N
  let j := X.restrictVertex N T i
  obtain ⟨⟨V, hV⟩, hfree⟩ := h N K S Y j hN (X.isHughesFree_restrictVertex N T i hN hi)
  obtain ⟨q, hq, -⟩ := X.existsUnique_restrictTreeRingHom N T i
  refine ⟨_, X.isHughesFree_of_restrict N (hfree V hV), fun U m n A => ?_⟩
  have hh := hV.2.2 (U.comp q) m n (A.map (Y.treeRingOf S j))
  have he : (A.map (Y.treeRingOf S j)).map (U.comp q).map =
      A.map fun x => U.map (X.treeRingOf T i x) := by
    ext a b
    exact congrArg U.map (hq (A a b))
  rw [he] at hh
  exact hh

theorem exists_embedding_of_rank_eq {B : DivRep (X.sub N)} (hB : B.IsEpic)
    (U : DivRep (X.treeRing T i))
    (h : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub N)),
      rightRank (A.map B.map) = rightRank (A.map fun x => U.map (X.treeRingOf T i x))) :
    ∃ e : B.D →+* U.D, ∀ s : X.sub N, e (B.map s) = U.map (X.treeRingOf T i s) := by
  let D := X.treeRep T i U
  let F := X.coefficientField D N
  let j := X.coefficientRep D (show N ≤ ⊤ from le_top)
  have he : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (X.sub N)),
      rightRank (A.map B.map) = rightRank (A.map j.map) := by
    intro n A
    rw [h]
    have eq : rightRank ((A.map j.map).map F.subtype) = rightRank (A.map j.map) := by
      erw [rightRank_eq_columnRank, rightRank_eq_columnRank, columnRank_map]
    exact eq
  obtain ⟨φ, hφ, -⟩ := DivRep.existsUnique_ringEquiv_of_rightRank_eq hB
    (X.isEpic_coefficientRep D le_top) he
  exact ⟨F.subtype.comp φ.toRingHom, fun s => congrArg F.subtype (hφ s)⟩

end B0192.CrossedProduct

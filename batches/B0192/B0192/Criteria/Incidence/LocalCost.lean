module

public import B0192.Criteria.Incidence.VertexRank

public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix VertexDiagram

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] {μ : Type*} [Fintype μ]
  {x : μ → T.V} {v w : I → T.V} {P Q : Matrix μ (Σ j, ι j) (X.treeRing T i)}
  {n : I → ℕ} {M : I → Subgroup G}

theorem blockIncidenceCost_eq_sum (U : DivRep (X.treeRing T i))
    (hp : ∀ a j b, IsVertexEntry T X i (x a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsVertexEntry T X i (x a) (w j) (Q a ⟨j, b⟩))
    (hm : ∀ j, M j ≤ stabilizer G (v j) ⊓ stabilizer G (w j))
    (W : ∀ j, Matrix (ι j) (Fin (n j)) (X.coefficientField (X.treeRep T i U) (M j))) :
    let f : ∀ j, X.coefficientField (X.treeRep T i U) (M j) →+* U.D :=
      fun j => (X.coefficientField (X.treeRep T i U) (M j)).subtype
    let Y := incidenceBlock f W
    let C := Σ j, Fin (n j)
    let y : C ⊕ C → T.V := Sum.elim (fun b => v b.1) (fun b => w b.1)
    let A := fromCols (P.map U.map * Y) (Q.map U.map * Y)
    ∀ {J : Type u} [DecidableEq J] [Fintype J] (t : J → T.V), Function.Injective t →
      ∀ (r : μ → J) (c : C ⊕ C → J), (∀ a, orbitRep G (x a) = t (r a)) →
        (∀ b, orbitRep G (y b) = t (c b)) →
        ∃ B : ∀ j, Matrix {a // r a = j} {b // c b = j} (i (t j)).D,
          (∀ j (a : {a // r a = j}) (b : {b // c b = j}),
            U.map (frame T X i (x a.val)) * A a.val b.val *
              U.map (↑(frame T X i (y b.val))⁻¹ : X.treeRing T i) =
              U.map (X.vertexMap T i (t j) (B j a b))) ∧
          blockIncidenceCost f (P.map U.map) (Q.map U.map) W =
            Fintype.card (Σ j, ι j) - (∑ j, columnRank (W j)) + ∑ j, columnRank (B j) := by
  intro f Y C y A J _ _ t ht r c hr hc
  obtain ⟨L, hl, he⟩ := exists_vertexEntry_matrix_of_incidence U hp hq hm W
  obtain ⟨B, hb, hB⟩ := columnRank_eq_sum_of_vertexEntries U
    (x := x) (y := y) hl t ht r c hr hc
  have he' : L.map U.map = A := he
  refine ⟨B, ?_, ?_⟩
  · intro j a b
    rw [← he', Matrix.map_apply, ← map_mul, ← map_mul, hb j a b]
  · change Fintype.card (Σ j, ι j) - (∑ j, columnRank (W j)) + columnRank A = _
    rw [← he', hB]


end B0192.CrossedProduct

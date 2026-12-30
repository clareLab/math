module

public import B0192.Criteria.Incidence.Flags

public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix VertexDiagram

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (U : DivRep (X.treeRing T i)) {μ ν : Type*} [Fintype μ] [Fintype ν]
  {x : μ → T.V} {y : ν → T.V} {A : Matrix μ ν (X.treeRing T i)}

theorem columnRank_eq_sum_of_vertexEntries
    (ha : ∀ a b, IsVertexEntry T X i (x a) (y b) (A a b))
    {J : Type*} [DecidableEq J] [Fintype J] (t : J → T.V) (ht : Function.Injective t)
    (r : μ → J) (c : ν → J) (hr : ∀ a, orbitRep G (x a) = t (r a))
    (hc : ∀ b, orbitRep G (y b) = t (c b)) :
    ∃ B : ∀ j, Matrix {a // r a = j} {b // c b = j} (i (t j)).D,
      (∀ j (a : {a // r a = j}) (b : {b // c b = j}),
        (frame T X i (x a.val) : X.treeRing T i) * A a.val b.val *
          ↑(frame T X i (y b.val))⁻¹ = X.vertexMap T i (t j) (B j a b)) ∧
      columnRank (A.map U.map) = ∑ j, columnRank (B j) := by
  have hex (a : μ) (b : ν) (z : T.V) (hz : orbitRep G (y b) = z) :
      ∃ d : (i z).D, (frame T X i (x a) : X.treeRing T i) * A a b * ↑(frame T X i (y b))⁻¹ =
        X.vertexMap T i z d := by
    subst z
    rcases ha a b with h | ⟨_, h⟩
    · exact ⟨0, by rw [h, mul_zero, zero_mul, map_zero]⟩
    exact h
  choose B hb using fun j (a : {a // r a = j}) (b : {b // c b = j}) =>
    hex a.val b.val (t j) ((hc b.val).trans (congrArg t b.property))
  let M := fun j => Matrix.of (B j)
  refine ⟨M, hb, ?_⟩
  let L (a : μ) := U.map (frame T X i (x a))
  let R (b : ν) := U.map (↑(frame T X i (y b))⁻¹ : X.treeRing T i)
  have hl (a) : L a ≠ 0 := ((frame T X i (x a)).isUnit.map U.map).ne_zero
  have hR (b) : R b ≠ 0 := (((frame T X i (y b))⁻¹).isUnit.map U.map).ne_zero
  let Z := Matrix.of fun a b => L a * (A.map U.map) a b * R b
  let f (j : J) := U.map.comp (X.vertexMap T i (t j))
  let e := Equiv.sigmaFiberEquiv r
  let d := Equiv.sigmaFiberEquiv c
  have he : Z.submatrix e d = blockDiagonal' fun j => (M j).map (f j) := by
    ext ⟨j, a⟩ ⟨k, b⟩
    change L a.val * U.map (A a.val b.val) * R b.val = _
    by_cases hj : j = k
    · subst k
      rw [blockDiagonal'_apply_eq]
      unfold L R
      rw [← map_mul, ← map_mul, hb j a b]
      rfl
    have hz : A a.val b.val = 0 := by
      rcases ha a.val b.val with h | ⟨h, _⟩
      · exact h
      rw [hr, hc, a.property, b.property] at h
      exact (hj (ht h.symm)).elim
    rw [hz, map_zero, mul_zero, zero_mul, blockDiagonal'_apply_ne _ _ _ hj]
  calc
    columnRank (A.map U.map) = columnRank Z := (columnRank_scale _ L R hl hR).symm
    _ = columnRank (Z.submatrix e d) := (columnRank_submatrix Z e d).symm
    _ = ∑ j, columnRank (M j) := by
      rw [he, columnRank_blockDiagonal'_eq_sum]
      exact Finset.sum_congr rfl fun j _ => columnRank_map _ _


end B0192.CrossedProduct

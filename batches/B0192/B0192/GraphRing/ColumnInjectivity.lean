module

public import B0192.GraphRing.LocalColumn
public import B0192.Sylvester.Stabilization

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i) (o : T.V)

open Matrix

variable {μ κ : Type} [Fintype κ] [Finite T.EdgeOrbit] {x : μ → T.V}
  {A : Matrix μ κ (X.treeRing T i)}

include P in
theorem eq_zero_of_no_local_column (hi : ∀ v, (i v).IsEpic)
    (hA : ∀ j, IsEdgeColumn T X i x (fun y => A y j)) (hn : ¬ HasLocalColumn T X i x A)
    (b : κ → X.treeRing T i) (hb : ∀ y, (∑ j, A y j * b j) = 0 ∨
      (x y = o ∧ (∑ j, A y j * b j) = 1)) : ∀ j, b j = 0 := by
  obtain ⟨q⟩ := P.nonempty_representation o hi
  let m := P.emptyVector o
  intro j
  by_contra hj
  have hm : q.map (b j) m ≠ 0 := by
    intro he
    exact hj (q.injective_map_emptyVector (he.trans (map_zero (q.applyVector m)).symm))
  apply hn
  refine q.hasLocalColumn A hA (fun k => q.map (b k) m) ⟨j, hm⟩ ?_
  intro w hw y
  have he : (∑ k, q.applyVector (q.map (b k) m) (A y k)) =
      q.applyVector m (∑ k, A y k * b k) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show q.applyVector m (A y k * b k) = q.map (A y k * b k) m from rfl, map_mul]
    rfl
  rw [he]
  rcases hb y with h | ⟨h, h'⟩
  · rw [h, map_zero, map_zero]
  · rw [h, h']
    have h1 : q.applyVector m 1 = m := by
      change q.map 1 m = m
      rw [map_one]; rfl
    rw [h1]
    exact q.component_emptyVector w hw

variable [Fintype μ] [DecidableEq μ]

include P in
theorem satisfiesNullity_of_no_local_column [Nontrivial (X.treeRing T i)]
    (hi : ∀ v, (i v).IsEpic) (hA : ∀ j, IsEdgeColumn T X i x (fun y => A y j))
    (hn : ¬ HasLocalColumn T X i x A) : SatisfiesNullity A := by
  apply satisfiesNullity_of_injective
  · intro p B hB
    obtain ⟨v⟩ := T.isTree.connected.nonempty
    ext j k
    exact P.eq_zero_of_no_local_column v hi hA hn (fun t => B t k)
      (fun y => Or.inl (congrArg (fun M => M y k) hB)) j
  intro C hC
  have hh : C = 0 := by
    ext j k
    apply P.eq_zero_of_no_local_column (x k) hi hA hn (fun t => C t k) _ j
    intro y
    have he := congrArg (fun M => M y k) hC
    by_cases h : y = k
    · exact Or.inr ⟨congrArg x h, by simpa [Matrix.mul_apply, Matrix.one_apply, h] using he⟩
    · exact Or.inl (by simpa [Matrix.mul_apply, Matrix.one_apply, h] using he)
  have he : IsEmpty μ := ⟨fun y => by
    have h := congrArg (fun M => M y y) hC
    simp [hh] at h⟩
  simp

end B0192.CrossedProduct.VertexDiagram

end

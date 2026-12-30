module

public import B0192.GraphRing.ColumnInjectivity
public import B0192.Sylvester.UnitPivot

@[expose] public section

noncomputable section

namespace B0192.CrossedProduct.VertexDiagram

open MulAction InvolutiveGraph Finsupp

universe u

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  (P : VertexDiagram T X i)

open Matrix

variable {μ κ σ : Type} {x : μ → T.V} {z : σ → T.V} {A : Matrix μ κ (X.treeRing T i)}

def IsIncidenceColumn (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (x : μ → T.V)
    (v : μ → X.treeRing T i) : Prop :=
  (∃ t, ∀ y, IsVertexEntry T X i (x y) t (v y)) ∨ IsEdgeColumn T X i x v

theorem IsIncidenceColumn.mul [Fintype μ] (M : Matrix σ μ (X.treeRing T i))
    (hM : ∀ s y, IsVertexEntry T X i (z s) (x y) (M s y)) (j : κ)
    (h : IsIncidenceColumn T X i x (fun y => A y j)) :
    IsIncidenceColumn T X i z (fun s => (M * A) s j) := by
  rcases h with ⟨t, ht⟩ | ⟨e, p, r, hp, hr, he⟩
  · exact Or.inl ⟨t, fun s => IsVertexEntry.sum Finset.univ _ fun y _ =>
      (hM s y).mul (ht y)⟩
  refine Or.inr ⟨e, (fun s => ∑ y, M s y * p y), (fun s => ∑ y, M s y * r y), ?_, ?_, ?_⟩
  · exact fun s => IsVertexEntry.sum _ _ fun y _ => (hM s y).mul (hp y)
  · exact fun s => IsVertexEntry.sum _ _ fun y _ => (hM s y).mul (hr y)
  intro s
  dsimp only
  rw [Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by rw [show A y j = _ from he y, mul_add]

variable [Fintype μ] [DecidableEq μ] [Fintype κ] [DecidableEq κ]

include P in
omit [Fintype μ] in
theorem eliminationMatrix_entry {v : Matrix μ Unit (X.treeRing T i)} {t : T.V}
    (hv : ∀ y, IsVertexEntry T X i (x y) t (v y ())) {a : μ} {c : X.treeRing T i}
    (hc : IsVertexEntry T X i t (x a) c) (s : {y // y ≠ a}) (y : μ) :
    IsVertexEntry T X i (x s) (x y) (eliminationMatrix v a c s y) := by
  have h : IsVertexEntry T X i (x s) (x y) (if s.val = y then 1 else 0) := by
    split
    · next hy =>
      subst y
      simpa only [map_one] using IsVertexEntry.vertex P (x s) 1
    · exact IsVertexEntry.zero
  have h' : IsVertexEntry T X i t (x y) (if a = y then c else 0) := by
    split
    · next hy => subst y; exact hc
    · exact IsVertexEntry.zero
  rw [eliminationMatrix, Matrix.of_apply, sub_eq_add_neg]
  exact h.add ((hv s).mul h').neg

variable [Finite T.EdgeOrbit] [Nontrivial (X.treeRing T i)]

include P in
theorem satisfiesNullity_incidenceColumns (hi : ∀ v, (i v).IsEpic)
    (h : ∀ j, IsIncidenceColumn T X i x (fun y => A y j)) : SatisfiesNullity A := by
  classical
  suffices hh : ∀ n : ℕ, ∀ (μ κ : Type) [Fintype μ] [DecidableEq μ] [Fintype κ]
      [DecidableEq κ] (x : μ → T.V) (A : Matrix μ κ (X.treeRing T i)), Fintype.card κ = n →
      (∀ j, IsIncidenceColumn T X i x (fun y => A y j)) → SatisfiesNullity A from
    hh _ _ _ x A rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro μ κ _ _ _ _ x A hn ha
    by_cases hl : HasLocalColumn T X i x A
    · obtain ⟨t, b, ⟨j, hj⟩, hb⟩ := hl
      apply satisfiesNullity_of_unit_column A b j hj
      let J := {k // k ≠ j}
      let M : Matrix μ J (X.treeRing T i) := A.submatrix id Subtype.val
      let v : Matrix μ Unit (X.treeRing T i) := Matrix.of fun y _ => ∑ k, A y k * b k
      have hv (y) : IsVertexEntry T X i (x y) t (v y ()) := hb y
      have hm (k : J) : IsIncidenceColumn T X i x (fun y => M y k) := ha k
      have hlt : Fintype.card J < n := by
        rw [← hn, ← card_delete j]
        exact Nat.lt_succ_self _
      change SatisfiesNullity (fromCols M v)
      by_cases hz : ∀ a, v a () = 0
      · have he : v = 0 := by ext a k; exact hz a
        rw [he]
        exact (ih _ hlt _ _ x M rfl hm).fromCols_zero
      obtain ⟨a, hne⟩ := not_forall.mp hz
      obtain ⟨c, hc, h₁, h₂⟩ := (hv a).inverse hne
      apply satisfiesNullity_of_unit_pivot M v a c h₁ h₂
      exact ih _ hlt _ _ (fun y => x y.val) _ rfl fun k =>
        IsIncidenceColumn.mul (A := M) _ (P.eliminationMatrix_entry hv hc) k (hm k)
    apply P.satisfiesNullity_of_no_local_column hi _ hl
    intro j
    apply (ha j).resolve_left
    rintro ⟨t, ht⟩
    refine hl ⟨t, (fun k => if k = j then 1 else 0), ⟨j, by simp⟩, fun y => ?_⟩
    simpa [mul_ite] using ht y

end B0192.CrossedProduct.VertexDiagram

end

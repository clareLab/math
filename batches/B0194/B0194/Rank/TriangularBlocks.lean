module

public import B0194.Rank.TriangularProduct
public import B0194.Rank.FormulaBlocks

@[expose] public noncomputable section

namespace B0194.TriangularSystem

open PP Matrix

universe u

variable {R : Type u} [Ring R] (D : TriangularSystem R)
  {κ μ ν α : Type} [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]

variable (A : Matrix μ κ R) (C : Matrix μ α R) (B : Matrix ν α R)
  (b : D.Bound (fromBlocks A C 0 B))

def leftBound : D.Bound A where
  input e := sectionLeft (b.input e)
  output v := sectionLeft (b.output v)
  input_pp e := (split_right (D.edgeRank e) (b.input_pp e)).1
  output_pp v := (split_right (D.vertexRank v) (b.output_pp v)).1
  kill := by
    intro e M x hx
    have h := b.kill e M (Sum.elim x 0) hx
    rw [nullSpace, act_blocks_left] at h
    exact funext fun i => congrFun h (Sum.inl i)
  range := by
    intro v M x
    unfold sectionLeft
    rw [← act_blocks_left A C B]
    exact b.range v M _
  maps := by
    intro i M x hx
    unfold sectionLeft
    rw [← act_blocks_left A C B]
    exact b.maps i M _ hx

def rightBound : D.Bound B where
  input e := projectRight (b.input e)
  output v := projectRight (b.output v)
  input_pp e := (split_right (D.edgeRank e) (b.input_pp e)).2.1
  output_pp v := (split_right (D.vertexRank v) (b.output_pp v)).2.1
  kill := by
    rintro e M y ⟨x, hx⟩
    have h := b.kill e M (Sum.elim x y) hx
    unfold nullSpace at h ⊢
    have hh := act_blocks_right A C B (D.edge e) (M := M) (Sum.elim x y)
    rw [h] at hh
    exact hh.symm
  range := by
    intro v M y
    let x := Sum.elim (0 : Tuple M κ) y
    let z := act ((fromBlocks A C 0 B).map (D.vertex v)) x
    refine ⟨z ∘ Sum.inl, ?_⟩
    have he : Sum.elim (z ∘ Sum.inl) (act (B.map (D.vertex v)) y) = z := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact congrFun (act_blocks_right A C B (D.vertex v) x).symm j
    rw [he]
    exact b.range v M _
  maps := by
    rintro i M y ⟨x, hx⟩
    let z := act ((fromBlocks A C 0 B).map (D.arrow i)) (M := M) (Sum.elim x y)
    refine ⟨z ∘ Sum.inl, ?_⟩
    have he : Sum.elim (z ∘ Sum.inl) (act (B.map (D.arrow i)) y) = z := by
      funext j
      cases j with
      | inl j => rfl
      | inr j =>
        exact congrFun
          (act_blocks_right A C B (D.arrow i) (M := M) (Sum.elim x y)).symm j
    rw [he]
    exact b.maps i M _ hx

theorem cost_split :
    b.cost = (D.leftBound A C B b).cost + (D.rightBound A C B b).cost := by
  unfold Bound.cost
  rw [add_add_add_comm (∑ e, _) (∑ v, _) (∑ e, _) (∑ v, _),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.card_sum, Nat.cast_add, (split_right (D.edgeRank e) (b.input_pp e)).2.2]
    exact add_sub_add_comm _ _ _ _
  · exact Finset.sum_congr rfl fun v _ => (split_right (D.vertexRank v) (b.output_pp v)).2.2

theorem le_value_triangular :
    D.value A + D.value B ≤ D.value (fromBlocks A C 0 B) := by
  apply D.le_value
  intro b
  rw [D.cost_split A C B b]
  exact add_le_add (D.value_le _ _) (D.value_le _ _)

def directSumBound (a : D.Bound A) (c : D.Bound B) : D.Bound (fromBlocks A 0 0 B) where
  input e := product (a.input e) (c.input e)
  output v := product (a.output v) (c.output v)
  input_pp e := (a.input_pp e).product (c.input_pp e)
  output_pp v := (a.output_pp v).product (c.output_pp v)
  kill := by
    intro e M x hx
    exact act_diagonal_zero A B (D.edge e) x (a.kill e M _ hx.1) (c.kill e M _ hx.2)
  range := by
    intro v M x
    unfold product
    rw [act_diagonal_left, act_blocks_right]
    exact ⟨a.range v M _, c.range v M _⟩
  maps := by
    intro i M x hx
    unfold product
    rw [act_diagonal_left, act_blocks_right]
    exact ⟨a.maps i M _ hx.1, c.maps i M _ hx.2⟩

theorem cost_directSum (a : D.Bound A) (c : D.Bound B) :
    (D.directSumBound A B a c).cost = a.cost + c.cost := by
  unfold Bound.cost
  rw [add_add_add_comm (∑ e, _) (∑ v, _) (∑ e, _) (∑ v, _),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [directSumBound, Fintype.card_sum, Nat.cast_add,
      length_product _ (a.input_pp e) (c.input_pp e)]
    ring
  · exact Finset.sum_congr rfl fun v _ => length_product _ (a.output_pp v) (c.output_pp v)

theorem value_diagonal :
    D.value (fromBlocks A 0 0 B) = D.value A + D.value B := by
  refine le_antisymm ?_ (D.le_value_triangular A 0 B)
  rw [← sub_le_iff_le_add]
  apply D.le_value
  intro a
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  apply D.le_value
  intro c
  rw [sub_le_iff_le_add, add_comm, ← D.cost_directSum A B a c]
  exact D.value_le _ _

end B0194.TriangularSystem

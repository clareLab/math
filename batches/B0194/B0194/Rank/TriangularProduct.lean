module

public import B0194.Rank.TriangularSystem

@[expose] public noncomputable section

namespace B0194.TriangularSystem

open PP Matrix

universe u

variable {R : Type u} [Ring R] (D : TriangularSystem R)
  {κ μ ν α : Type} [Fintype κ] [Fintype μ] [Fintype ν] [Fintype α]

variable (A : Matrix μ κ R) (B : Matrix κ ν R)

def preimageBound (b : D.Bound A) : D.Bound (A * B) where
  input e M x := b.input e M (act (B.map (D.edge e)) x)
  output := b.output
  input_pp e := (b.input_pp e).precomp _
  output_pp := b.output_pp
  kill := by
    intro e M x hx
    unfold nullSpace
    rw [Matrix.map_mul, mul_act]
    exact b.kill e M _ hx
  range := by
    intro v M x
    rw [Matrix.map_mul, mul_act]
    exact b.range v M _
  maps := by
    intro i M x hx
    rw [D.arrow_mul, act_sum, mul_act, mul_act]
    exact (b.output_pp _).add (b.range _ M _) (b.maps i M _ hx)

def imageBound (b : D.Bound B) : D.Bound (A * B) where
  input := b.input
  output v := image (restrict (linearRelation (A.map (D.vertex v))) (b.output v))
  input_pp := b.input_pp
  output_pp v := (split_image (D.vertexRank v)
    ((admissible_linearRelation (D.vertexRank v) _).pp.restrict (b.output_pp v))).1
  kill := by
    intro e M x hx
    unfold nullSpace
    rw [Matrix.map_mul, mul_act, show act (B.map (D.edge e)) x = 0 from b.kill e M x hx,
      act_zero]
  range := by
    intro v M x
    rw [Matrix.map_mul, mul_act]
    exact ⟨_, rfl, b.range v M x⟩
  maps := by
    intro i M x hx
    have hz : act ((B.map (D.edge (D.source i))).map (D.inclusion i)) x = 0 :=
      b.kill _ (scalars (D.inclusion i) M) x hx
    rw [D.arrow_mul, act_sum, mul_act, mul_act, hz, act_zero, add_zero]
    exact ⟨_, rfl, b.maps i M x hx⟩

theorem value_mul_le_left : D.value (A * B) ≤ D.value A := by
  refine D.le_value A fun b => (D.value_le _ (D.preimageBound A B b)).trans ?_
  exact add_le_add (Finset.sum_le_sum fun e _ =>
    length_precomp (D.edgeRank e) (B.map (D.edge e)) (b.input_pp e)) le_rfl

theorem value_mul_le_right : D.value (A * B) ≤ D.value B := by
  refine D.le_value B fun b => (D.value_le _ (D.imageBound A B b)).trans ?_
  exact add_le_add le_rfl (Finset.sum_le_sum fun v _ =>
    (admissible_linearRelation (D.vertexRank v) (A.map (D.vertex v))).image_restrict_le
      (b.output_pp v))

theorem value_submatrix (e : ν → μ) (f : α → κ) :
    D.value (A.submatrix e f) ≤ D.value A := by
  classical
  have he : A.submatrix e f = (1 : Matrix μ μ R).submatrix e id * A *
      (1 : Matrix κ κ R).submatrix id f := by
    conv_rhs => arg 1; arg 2; rw [← A.submatrix_id_id]
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.mul_one]
  rw [he]
  exact (D.value_mul_le_left _ _).trans (D.value_mul_le_right _ _)

theorem value_reindex (e : ν ≃ μ) (f : α ≃ κ) :
    D.value (A.submatrix e f) = D.value A := by
  refine le_antisymm (D.value_submatrix _ _ _) ?_
  have h := D.value_submatrix (A.submatrix e f) e.symm f.symm
  rwa [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.self_comp_symm,
    Matrix.submatrix_id_id] at h

end B0194.TriangularSystem

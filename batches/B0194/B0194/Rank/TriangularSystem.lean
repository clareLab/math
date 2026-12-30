module

public import B0194.Rank.FormulaOperations

@[expose] public noncomputable section

namespace B0194

open PP Matrix

universe u

namespace TriangularSystem

variable {R : Type u} [Ring R] (D : TriangularSystem R)
  {κ μ ν : Type} [Fintype κ] [Fintype μ] [Fintype ν]

structure Bound (A : Matrix μ κ R) where
  input : ∀ e, Formula (D.S e) κ
  output : ∀ v, Formula (D.T v) μ
  input_pp : ∀ e, Definable (input e)
  output_pp : ∀ v, Definable (output v)
  kill : ∀ e, input e ≤ nullSpace (A.map (D.edge e))
  range : ∀ v (M : TestModule (D.T v)) (x : Tuple M κ), output v M (act (A.map (D.vertex v)) x)
  maps : ∀ i (M : TestModule (D.T (D.target i))) (x : Tuple M κ),
    input (D.source i) (scalars (D.inclusion i) M) x →
      output (D.target i) M (act (A.map (D.arrow i)) x)

variable {D} {A : Matrix μ κ R}

def Bound.cost (b : D.Bound A) : ℝ :=
  (∑ e, ((Fintype.card κ : ℝ) - length (D.edgeRank e) (b.input e))) +
    ∑ v, length (D.vertexRank v) (b.output v)

theorem Bound.nonneg (b : D.Bound A) : 0 ≤ b.cost :=
  add_nonneg
    (Finset.sum_nonneg fun e _ => sub_nonneg.mpr (length_bounds _ (b.input_pp e)).2)
    (Finset.sum_nonneg fun v _ => (length_bounds _ (b.output_pp v)).1)

variable (D) (A)

def trivialBound : D.Bound A where
  input _ _ x := x = 0
  output _ := ⊤
  input_pp _ := definable_zero
  output_pp _ := definable_top
  kill := by
    rintro e M x (rfl : x = 0)
    exact act_zero _
  range _ _ _ := trivial
  maps _ _ _ _ := trivial

def value : ℝ := sInf (Set.range (Bound.cost (D := D) (A := A)))

theorem le_value {r : ℝ} (h : ∀ b : D.Bound A, r ≤ b.cost) : r ≤ D.value A :=
  le_csInf ⟨_, D.trivialBound A, rfl⟩ (by rintro _ ⟨b, rfl⟩; exact h b)

theorem value_nonneg : 0 ≤ D.value A := D.le_value A Bound.nonneg

theorem value_le (b : D.Bound A) : D.value A ≤ b.cost :=
  csInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact c.nonneg⟩ (Set.mem_range_self b)

omit [Fintype μ] [Fintype ν] in
theorem arrow_mul (B : Matrix κ ν R) (i : D.I) :
    (A * B).map (D.arrow i) = A.map (D.vertex (D.target i)) * B.map (D.arrow i) +
      A.map (D.arrow i) * (B.map (D.edge (D.source i))).map (D.inclusion i) := by
  ext j k
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, D.leibniz,
    Finset.sum_add_distrib]

theorem arrow_one (i : D.I) : D.arrow i 1 = 0 := by
  have h := D.leibniz i 1 1
  simpa using h.symm

end TriangularSystem

end B0194

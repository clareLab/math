module

public import B0170.Qubit.Boundary
public import B0170.Qubit.ProductState

@[expose] public section

namespace B0170

open B0047

theorem starWeight_eq_edgeSum_product : starWeight 6400 16 = edgeSum (starEdges 6400 16) 1 := by
  funext u v
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [starWeight, edgeSum, edgeW, starEdges, Party5.site]

def robustNat (U : Finset Site5) : ℕ := 160 * h5Nat U + RByCard U.card

theorem bulkBase4_productState_eq (U : Finset Site5) :
    bulkBase4 productPlace productState U = robustNat U := by
  rw [bulkBase4_productState, robustNat, RNat_eq]
  push_cast
  ring

def boundaryNat (S : Finset Party5) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun W : Finset Site5 =>
    cutList (starEdges 6400 16) (W.disjSum S) + robustNat W

theorem boundary_productState_eq (S : Finset Party5) :
    minGeneralizedEntropy (starWeight 6400 16) (bulkBase4 productPlace productState) S =
      boundaryNat S := by
  have h : ∀ W : Finset Site5, cutWeight (starWeight 6400 16) (W.disjSum S) +
      bulkBase4 productPlace productState W =
      ((cutList (starEdges 6400 16) (W.disjSum S) + robustNat W : ℕ) : ℝ) / 1 := by
    intro W
    rw [starWeight_eq_edgeSum_product, cutWeight_edgeSum, bulkBase4_productState_eq]
    push_cast
    ring
  unfold minGeneralizedEntropy
  simp only [h]
  rw [inf'_natCast_div _ (by norm_num), div_one]
  rfl

theorem boundaryNat_values : boundaryNat {.A, .B, .C} = 3472 ∧
    boundaryNat {.A, .B, .D} = 4272 ∧ boundaryNat {.A, .B, .E} = 4112 ∧
    boundaryNat {.A, .C, .D} = 3952 ∧ boundaryNat {.A, .D, .E} = 4272 ∧
    boundaryNat {.B, .C, .E} = 4272 ∧ boundaryNat {.B, .D, .E} = 4112 ∧
    boundaryNat {.A, .B} = 2962 ∧ boundaryNat {.A, .C} = 2962 ∧ boundaryNat {.A, .D} = 3442 ∧
    boundaryNat {.B, .C} = 3122 ∧ boundaryNat {.B, .E} = 3762 ∧ boundaryNat {.D, .E} = 4242 ∧
    boundaryNat {.A, .B, .C, .D} = 4082 ∧ boundaryNat {.A, .B, .C, .E} = 3922 ∧
    boundaryNat {.A, .B, .D, .E} = 3442 := by
  decide +kernel

theorem ineq5Left_boundary_productState :
    ineq5Left (minGeneralizedEntropy (starWeight 6400 16)
      (bulkBase4 productPlace productState)) = 31936 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := boundaryNat_values
  simp only [ineq5Left, boundary_productState_eq, h1, h2, h3, h4, h5, h6, h7]
  norm_num

theorem ineq5Right_boundary_productState :
    ineq5Right (minGeneralizedEntropy (starWeight 6400 16)
      (bulkBase4 productPlace productState)) = 31938 := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := boundaryNat_values
  simp only [ineq5Right, boundary_productState_eq, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  norm_num

end B0170

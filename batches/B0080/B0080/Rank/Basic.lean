module

public import B0080.Statements.Main
public import Lueck.Nullity.Basic

@[expose] public section

namespace B0080

variable {k G I J : Type*} [Field k] [Group G]

theorem smul_eq_iff_inv_mul_eq (N : Subgroup G) [N.Normal] (g : G) (x y : G ⧸ N) :
    g • y = x ↔ x⁻¹ * (g : G ⧸ N) = y⁻¹ := by
  induction y using QuotientGroup.induction_on with
  | H b =>
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.mk_mul]
    constructor
    · rintro rfl
      group
    · intro h
      rw [inv_mul_eq_iff_eq_mul] at h
      rw [h]
      group

theorem permutationImage_eq_submatrix (A : Matrix I J (MonoidAlgebra k G)) (N : Subgroup G)
    [N.Normal] :
    permutationImage A N = (Lueck.matrixAt A N).submatrix
      (Equiv.prodCongr (Equiv.refl I) (Equiv.inv (G ⧸ N)))
      (Equiv.prodCongr (Equiv.refl J) (Equiv.inv (G ⧸ N))) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp only [permutationImage, Lueck.matrixAt, Lueck.pair, Matrix.of_apply,
    Matrix.submatrix_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.inv_apply, Prod.map,
    id]
  refine Finsupp.sum_congr fun g _ => ?_
  by_cases h : g • y = x
  · simp [h, (smul_eq_iff_inv_mul_eq N g x y).mp h]
  · have h' : ¬x⁻¹ * (g : G ⧸ N) = y⁻¹ := fun h' => h ((smul_eq_iff_inv_mul_eq N g x y).mpr h')
    simp [h, h']

theorem normalizedRank_eq_sub [Fintype I] [Fintype J] (A : Matrix I J (MonoidAlgebra k G))
    (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    normalizedRank A N = Fintype.card J - Lueck.normalizedNullity A N := by
  classical
  let := Fintype.ofFinite (G ⧸ N)
  have h1 := Lueck.rank_add_nullity A N
  have h2 : Module.finrank k (Submodule.span k (Set.range (permutationImage A N).transpose)) =
      (Lueck.matrixAt A N).rank := by
    rw [permutationImage_eq_submatrix, ← Matrix.rank_submatrix (Lueck.matrixAt A N)
      (Equiv.prodCongr (Equiv.refl I) (Equiv.inv (G ⧸ N)))
      (Equiv.prodCongr (Equiv.refl J) (Equiv.inv (G ⧸ N))), Matrix.rank_eq_finrank_span_cols]
    rfl
  have hpos : (0 : ℝ) < N.index := Lueck.index_cast_pos N
  rw [normalizedRank, h2, Lueck.normalizedNullity, eq_sub_iff_add_eq, ← add_div,
    div_eq_iff hpos.ne']
  exact_mod_cast h1

end B0080

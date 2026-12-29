module

public import B0183.ProP.GroupReduction
public import B0183.ProP.RankLifting

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra IsLocalRing MatrixRepresentation Submodule.IsPrincipal

universe u v

variable {R : Type u} [CommRing R] [IsDomain R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ}

def integralRepresentation (R : Type u) [CommRing R] (U : OpenNormalSubgroup G)
    [Fintype (GroupQuotient U)] [DecidableEq (GroupQuotient U)] :
    completedGroupAlgebra G R →+* Matrix (GroupQuotient U) (GroupQuotient U) R :=
  (regularRingHom _ _).comp (quotientEvaluation R U).toRingHom

def localizedRepresentation (R : Type u) [CommRing R] (U : OpenNormalSubgroup G)
    [Fintype (GroupQuotient U)] [DecidableEq (GroupQuotient U)] :
    completedGroupAlgebra G R →+*
      Matrix (GroupQuotient U) (GroupQuotient U) (FractionRing R) :=
  (regularRingHom _ _).comp ((fractionEvaluation R U).toRingHom.comp
    (toLocalization G R).toRingHom)

variable (U : OpenNormalSubgroup G) [Fintype (GroupQuotient U)] [DecidableEq (GroupQuotient U)]

omit [IsDomain R] [IsTopologicalGroup G] [CompactSpace G] in
theorem integralRepresentation_scalar (s : R) :
    integralRepresentation R U (algebraMap R _ s) = s • 1 := by
  refine Matrix.ext fun i j => ?_
  change (algebraMap R (MonoidAlgebra R (GroupQuotient U)) s).coeff (i * j⁻¹) = _
  have hs : algebraMap R (MonoidAlgebra R (GroupQuotient U)) s = s • 1 :=
    Algebra.algebraMap_eq_smul_one s
  rw [hs, coeff_smul_apply]
  by_cases h : i = j <;> simp [MonoidAlgebra.one_def, mul_inv_eq_one, h]

omit [IsDomain R] [IsTopologicalGroup G] [CompactSpace G] in
theorem localizedRepresentation_scalar (s : R) :
    localizedRepresentation R U (algebraMap R _ s) = algebraMap R (FractionRing R) s • 1 := by
  refine Matrix.ext fun i j => ?_
  change (fractionEvaluation R U (toLocalization G R
    (algebraMap R _ s))).coeff (i * j⁻¹) = _
  rw [fractionEvaluation_toLocalization, coeff_mapRingHom]
  change algebraMap R (FractionRing R)
    ((algebraMap R (MonoidAlgebra R (GroupQuotient U)) s).coeff (i * j⁻¹)) = _
  have hs : algebraMap R (MonoidAlgebra R (GroupQuotient U)) s = s • 1 :=
    Algebra.algebraMap_eq_smul_one s
  rw [hs, coeff_smul_apply]
  by_cases h : i = j <;> simp [MonoidAlgebra.one_def, mul_inv_eq_one, h]

omit [IsDomain R] [IsTopologicalGroup G] [CompactSpace G] in
theorem quotientMatrix_integral (A : Mat (completedGroupAlgebra G R) a c) :
    quotientMatrix (A.map (toLocalization G R)) U =
      (evaluate (integralRepresentation R U) A).map (algebraMap R (FractionRing R)) := by
  refine Matrix.ext fun i j => ?_
  simp only [quotientMatrix, Matrix.of_apply, Matrix.map_apply,
    fractionEvaluation_toLocalization, coeff_mapRingHom]
  rfl

theorem exists_quotient_minor (A : Mat (completedGroupAlgebra G R) a c) (k : ℕ)
    (hk : (k : ℝ) < normalizedRank (A.map (toLocalization G R)) U) :
    ∃ (α : Type v) (_ : Fintype α) (_ : DecidableEq α)
      (i : α → Fin a × GroupQuotient U) (j : α → Fin c × GroupQuotient U),
      k * Fintype.card (GroupQuotient U) < Fintype.card α ∧
        ((evaluate (integralRepresentation R U) A).submatrix i j).det ≠ 0 := by
  classical
  have hc : U.toSubgroup.index = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  let M := quotientMatrix (A.map (toLocalization G R)) U
  have hh : k * Fintype.card (GroupQuotient U) < M.rank := by
    unfold normalizedRank at hk
    rw [hc, lt_div_iff₀ (by exact_mod_cast Fintype.card_pos)] at hk
    have h : k * Fintype.card (GroupQuotient U) < quotientRank (A.map (toLocalization G R)) U :=
      by exact_mod_cast hk
    convert h using 1
    unfold quotientRank
    congr!
  obtain ⟨i, j, hd⟩ := exists_det_submatrix_ne_zero M le_rfl
  let e : Fin M.rank ≃ ULift.{v} (Fin M.rank) := Equiv.ulift.symm
  refine ⟨_, inferInstance, inferInstance, i ∘ e.symm, j ∘ e.symm, by simpa using hh, ?_⟩
  have he : ((M.submatrix i j).reindex e e).det ≠ 0 := by rw [Matrix.det_reindex_self]; exact hd
  rw [Matrix.reindex_apply, Matrix.submatrix_submatrix] at he
  have hm := congrArg (fun Z => (Matrix.submatrix Z (i ∘ e.symm) (j ∘ e.symm)).det)
    (quotientMatrix_integral U A)
  change (M.submatrix (i ∘ e.symm) (j ∘ e.symm)).det = _ at hm
  rw [hm, ← RingHom.map_det_submatrix] at he
  exact fun h => he (by rw [h, map_zero])

end B0183

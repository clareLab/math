module

public import B0183.Series.ResidueRank
public import B0183.ProP.PrincipalExtension

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183

open IsLocalRing Series Submodule.IsPrincipal

universe u v w

def regularRingHom (K : Type u) [CommRing K] (H : Type v) [Group H] [Fintype H] [DecidableEq H] :
    MonoidAlgebra K H →+* Matrix H H K where
  toFun x := Matrix.of fun g h => x.coeff (g * h⁻¹)
  map_one' := by
    refine Matrix.ext fun i j => ?_
    simp [MonoidAlgebra.one_def, Finsupp.single_apply, Matrix.one_apply,
      eq_comm (a := (1 : H)), mul_inv_eq_one]
  map_mul' x y := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype _ _ (fun _ => mul_zero _)]
    exact Fintype.sum_equiv (Equiv.mulRight j) _ _ (fun y => by simp [mul_assoc])
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w} {R : Type u} [CommRing R] [IsDomain R]
  [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] (hp : (p : R) ∈ maximalIdeal R)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X) {a c n : ℕ}

def seriesMatrix (F : Mat (Series R X) a c) : Mat (LocalizedGroupAlgebra G R) a c :=
  (F.map (basisEvaluation (maximalIdeal R) hp hG b)).map (toLocalization G R)

def quotientRepresentation (U : OpenNormalSubgroup G) [Fintype (GroupQuotient U)]
    [DecidableEq (GroupQuotient U)] :
    Series R X →+* Matrix (GroupQuotient U) (GroupQuotient U) (FractionRing R) :=
  (regularRingHom _ _).comp ((fractionEvaluation R U).toRingHom.comp
    ((toLocalization G R).toRingHom.comp (basisEvaluation (maximalIdeal R) hp hG b)))

omit [IsDomain R] in
theorem quotientRepresentation_C (U : OpenNormalSubgroup G) [Fintype (GroupQuotient U)]
    [DecidableEq (GroupQuotient U)] (s : R) :
    quotientRepresentation hp hG b U (C s) = algebraMap R (FractionRing R) s • 1 := by
  refine Matrix.ext fun i j => ?_
  change (fractionEvaluation R U (toLocalization G R
    (basisEvaluation (maximalIdeal R) hp hG b (C s)))).coeff (i * j⁻¹) = _
  rw [fractionEvaluation_toLocalization, MonoidAlgebra.coeff_mapRingHom]
  change algebraMap R (FractionRing R)
    ((quotientSeriesEval (maximalIdeal R) hp hG b U (C s)).coeff (i * j⁻¹)) = _
  have hs : algebraMap R (MonoidAlgebra R (GroupQuotient U)) s = s • 1 :=
    Algebra.algebraMap_eq_smul_one s
  rw [quotientSeriesEval_C, hs, MonoidAlgebra.coeff_smul_apply]
  by_cases h : i = j <;>
    simp [MonoidAlgebra.one_def, mul_inv_eq_one, h]

variable [IsPrincipalIdealRing R]

theorem exists_residue_comparison (hp0 : (p : R) ≠ 0) (F : Mat (Series R X) n n) (hn : 0 < n)
    {m q : ℕ} (φ : Series R X →+* Mat R m m) (hφ : ∀ s, φ (C s) = s • 1)
    (i j : Fin q → Fin n × Fin m) (hq : (n - 1) * m < q)
    (hd : ((matrixEvaluation φ F).submatrix i j).det ≠ 0) :
    ∃ (d : ℕ) (B : Mat (Series R X) (n + d) (n + d)),
      innerRank (B.map (mapRingHom (residue R))) = n + d ∧
      ∀ U, normalizedRank (seriesMatrix hp hG b B) U ≤
        normalizedRank (seriesMatrix hp hG b F) U + d := by
  classical
  let s := generator (maximalIdeal R)
  have hs : ∀ a ∈ maximalIdeal R, s ∣ a := fun _ h => (mem_iff_generator_dvd _).mp h
  have hs0 : s ≠ 0 := by
    intro hz
    have h := hs _ hp
    rw [hz, zero_dvd_iff] at h
    exact hp0 h
  have hex : ∃ h : ℕ, ¬ s ^ h ∣ ((matrixEvaluation φ F).submatrix i j).det := by
    by_contra! h
    apply hd
    rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R)
      (maximalIdeal.isMaximal R).ne_top]
    exact (Submodule.mem_iInf _).mpr fun n => by
      obtain ⟨y, hy⟩ := h n
      rw [hy]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (generator_mem _) n)
  obtain ⟨h, hh⟩ := hex
  obtain ⟨d, B, hB, hcomp⟩ := exists_full_residue_matrix.{u, w, u, 0, v} φ hs
    (hφ s) hs0 h F hn i j (by simpa using hq) hh
  refine ⟨d, B, hB, fun U => ?_⟩
  let _ := Fintype.ofFinite (GroupQuotient U)
  have ha := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := FractionRing R) (mem_nonZeroDivisors_of_ne_zero hs0)
  have he := hcomp (quotientRepresentation hp hG b U) _ (quotientRepresentation_C hp hG b U s) ha
  have hu : U.toSubgroup.index = Fintype.card (GroupQuotient U) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hu' : 0 < (U.toSubgroup.index : ℝ) := by rw [hu]; exact_mod_cast Fintype.card_pos
  unfold normalizedRank
  rw [div_le_iff₀ hu', add_mul, div_mul_cancel₀ _ hu'.ne', hu]
  change quotientRank (seriesMatrix hp hG b B) U ≤
    quotientRank (seriesMatrix hp hG b F) U + d * Fintype.card (GroupQuotient U) at he
  exact_mod_cast he

end B0183

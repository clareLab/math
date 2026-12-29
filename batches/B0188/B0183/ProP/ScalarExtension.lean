module

public import B0183.ProP.PrincipalExtension

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra IsLocalRing

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G]
  {R : Type u} [CommRing R] {O : Type w} [CommRing O]

def mapCoefficients (G : Type v) [Group G] [TopologicalSpace G] (ι : R →+* O) :
    completedGroupAlgebra G R →+* completedGroupAlgebra G O where
  toFun x := ⟨fun U => mapRingHom _ ι (x.val U), fun U V h => by
    rw [quotientAlgebraMap_mapRingHom, x.property U V h]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)

variable [IsDomain R] [IsDomain O] [IsTopologicalGroup G] [CompactSpace G]
  {a c : ℕ} (ι : R →+* O) (hι : Function.Injective ι)

include hι in
theorem normalizedRank_mapCoefficients (A : Mat (completedGroupAlgebra G R) a c)
    (U : OpenNormalSubgroup G) :
    normalizedRank ((A.map (mapCoefficients G ι)).map (toLocalization G O)) U =
      normalizedRank (A.map (toLocalization G R)) U := by
  let B := (A.map (mapCoefficients G ι)).map (toLocalization G O)
  let M := A.map (toLocalization G R)
  let φ : FractionRing R →+* FractionRing O := IsFractionRing.map hι
  have he : quotientMatrix B U = (quotientMatrix M U).map φ := by
    refine Matrix.ext fun i j => ?_
    simp only [quotientMatrix, Matrix.of_apply, B, M, Matrix.map_apply,
      fractionEvaluation_toLocalization, coeff_mapRingHom]
    change algebraMap O (FractionRing O) ((mapRingHom _ ι ((A i.1 j.1).val U)).coeff _) = _
    rw [coeff_mapRingHom]
    simp [φ, IsFractionRing.map, IsLocalization.map_eq]
  let _ := Fintype.ofFinite (GroupQuotient U)
  unfold normalizedRank
  suffices quotientRank B U = quotientRank M U from
    congrArg (fun n : ℕ => (n : ℝ) / U.toSubgroup.index) this
  change (quotientMatrix B U).rank = (quotientMatrix M U).rank
  rw [he]
  exact le_antisymm (rank_map_le_of_injective φ (RingHom.id _) Function.injective_id _)
    (rank_map_le_of_injective (RingHom.id _) φ φ.injective _)

theorem exists_principal_model {p : ℕ} [Fact p.Prime] [IsNoetherianRing R] [IsLocalRing R]
    (hp : (p : R) ∈ maximalIdeal R) (A : Mat (LocalizedGroupAlgebra G R) a c) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : IsPrincipalIdealRing S)
      (_ : IsLocalRing S) (_ : IsAdicComplete (maximalIdeal S) S),
      (p : S) ∈ maximalIdeal S ∧ ∃ B : Mat (completedGroupAlgebra G S) a c,
        normalizedRank (B.map (toLocalization G S)) = normalizedRank A := by
  obtain ⟨s, hs, M, hM⟩ := exists_smul_matrix_eq A
  obtain ⟨S, _, _, _, _, _, f, hf, hS⟩ := exists_complete_principal_extension_of_natCast hp
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hS, M.map (mapCoefficients G f), funext fun U => ?_⟩
  rw [normalizedRank_mapCoefficients f hf, ← hM, normalizedRank_smul hs]

end B0183

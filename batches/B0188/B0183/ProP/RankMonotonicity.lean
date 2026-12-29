module

public import B0183.ProP.ModelInequality
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

open B0176

noncomputable section

namespace B0183

open MonoidAlgebra

universe u v w

section FiniteGroups

variable {k : Type u} [Field k] {C : Type v} [Group C] {H : Type w} [Group H]

def translationRepresentation (k : Type u) [Field k] (f : C →* H) :
    C →* Module.End k (H → k) where
  toFun g :=
    { toFun := fun x h => x ((f g)⁻¹ * h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext x h
    change x ((f 1)⁻¹ * h) = x h
    simp
  map_mul' g g' := by
    ext x h
    change x ((f (g * g'))⁻¹ * h) = x ((f g')⁻¹ * ((f g)⁻¹ * h))
    rw [map_mul, mul_inv_rev, mul_assoc]

variable [Fintype C] [Fintype H] (f : C →* H)

theorem sum_coeff_mapDomain (A : MonoidAlgebra k C) (x : H → k) :
    ∑ y, (mapDomainAlgHom k k f A).coeff y * x y = ∑ g, A.coeff g * x (f g) := by
  classical
  conv_lhs => rw [eq_sum_univ_smul_single A]
  simp only [map_sum, map_smul, coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Finsupp.single_apply, mul_ite, ite_mul]

theorem rank_regularMatrix_mapDomain_le {a b : ℕ}
    (A : Mat (MonoidAlgebra k C) a b) :
    (regularMatrix (A.map (mapDomainAlgHom k k f))).rank ≤
      Module.finrank k (LinearMap.range (modelMap (translationRepresentation k f) A)) := by
  let L : (Fin a → H → k) →ₗ[k] (Fin a × H → k) :=
    { toFun := Function.uncurry
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let T := modelMap (translationRepresentation k f) A
  have h : LinearMap.range (regularMatrix (A.map (mapDomainAlgHom k k f))).mulVecLin ≤
      (LinearMap.range T).map L := by
    rintro _ ⟨x, rfl⟩
    refine ⟨T (Function.curry x), LinearMap.mem_range_self _ _, ?_⟩
    funext q
    change T _ q.1 q.2 = _
    simp only [T, modelMap_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, regularMatrix, Matrix.of_apply, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (∑ g, (A q.1 j).coeff g * x (j, (f g)⁻¹ * q.2)) = _
    rw [← sum_coeff_mapDomain f (A q.1 j) (fun y => x (j, y⁻¹ * q.2))]
    refine Fintype.sum_equiv ((Equiv.inv H).trans (Equiv.mulRight q.2)) _ _ fun g => ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
    rw [show q.2 * (g⁻¹ * q.2)⁻¹ = g by group]
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

theorem card_mul_rank_mapDomain_le (p : ℕ) [Fact p.Prime] [CharP k p] (hC : IsPGroup p C)
    {a b : ℕ} (A : Mat (MonoidAlgebra k C) a b) :
    Fintype.card C * (regularMatrix (A.map (mapDomainAlgHom k k f))).rank ≤
      (regularMatrix A).rank * Fintype.card H := by
  have h := card_mul_finrank_range_modelMap_le (translationRepresentation k f) p hC A
  rw [Module.finrank_pi] at h
  exact (Nat.mul_le_mul_left _ (rank_regularMatrix_mapDomain_le f A)).trans h

end FiniteGroups

end B0183

namespace B0183

open MonoidAlgebra
open scoped TensorProduct

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] {R : Type u} [CommRing R]

theorem quotientAlgebraMap_mapRingHom {S : Type w} [CommRing S] (f : R →+* S)
    {U V : OpenNormalSubgroup G} (h : U ≤ V) (x : MonoidAlgebra R (GroupQuotient U)) :
    quotientAlgebraMap S h (MonoidAlgebra.mapRingHom _ f x) =
      MonoidAlgebra.mapRingHom _ f (quotientAlgebraMap R h x) := by
  rw [← sum_coeff_single x]
  simp [Finsupp.sum, quotientAlgebraMap]

theorem fractionEvaluation_compatible {U V : OpenNormalSubgroup G} (h : U ≤ V)
    (x : LocalizedGroupAlgebra G R) :
    quotientAlgebraMap (FractionRing R) h (fractionEvaluation R U x) =
      fractionEvaluation R V x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | tmul c y =>
    rw [fractionEvaluation_tmul, fractionEvaluation_tmul, map_smul,
      quotientAlgebraMap_mapRingHom, y.property U V h]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsDomain R]
  {p : ℕ} [Fact p.Prime] [CharP R p] {a b : ℕ}

theorem normalizedRank_antitone (hG : IsProPGroup p G) (A : Mat (LocalizedGroupAlgebra G R) a b) :
    Antitone (normalizedRank A) := by
  classical
  intro U V h
  let _ := Fintype.ofFinite (GroupQuotient U)
  let _ := Fintype.ofFinite (GroupQuotient V)
  have he : (A.map (fractionEvaluation R U)).map
      (mapDomainAlgHom (FractionRing R) (FractionRing R) (quotientHom h)) =
      A.map (fractionEvaluation R V) :=
    Matrix.ext fun i j => fractionEvaluation_compatible h (A i j)
  have hr := card_mul_rank_mapDomain_le (quotientHom h) p (hG.isPGroup_quotient U)
    (A.map (fractionEvaluation R U))
  rw [he, mul_comm (Fintype.card (GroupQuotient U))] at hr
  have hc : ∀ (W : OpenNormalSubgroup G) [Fintype (GroupQuotient W)],
      W.toSubgroup.index = Fintype.card (GroupQuotient W) := by
    intro W _
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  unfold normalizedRank
  rw [hc V, hc U, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast show quotientRank A V * Fintype.card (GroupQuotient U) ≤
    quotientRank A U * Fintype.card (GroupQuotient V) from hr

theorem positiveCharacteristicApproximation : Statements.PositiveCharacteristicApproximation := by
  intro p _ R _ _ _ G _ _ _ _ _ hG a b A
  have ha := normalizedRank_antitone hG A
  have hb : BddAbove (Set.range (normalizedRank A)) := by
    refine ⟨innerRank A, ?_⟩
    rintro _ ⟨U, rfl⟩
    exact normalizedRank_le_innerRank A U
  exact ⟨ha, fun c => (tendsto_atBot_ciSup ha hb).comp c.tendsto_atBot⟩

end B0183

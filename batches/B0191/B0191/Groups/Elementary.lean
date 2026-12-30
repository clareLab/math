module

public import B0191.Groups.NonHyperlinearEnvelope
public import B0191.Statements.Main
public import B0191.Hyperlinear.LinearResidual
public import B0191.Hyperlinear.NormalCentralizer

public section

namespace B0191

open Statements GroupApproximation
open B0062.Statements (EL)

universe v w

theorem finiteGeneration_groupRing {K G : Type} [CommRing K] [Group G]
    (hK : IsFinitelyGeneratedRing K) (hG : Group.FG G) :
    IsFinitelyGeneratedRing (MonoidAlgebra K G) := by
  have : Monoid.FG G := hG
  rw [isFinitelyGeneratedRing_iff_finiteType_int] at hK ⊢
  exact Algebra.FiniteType.trans hK (MonoidAlgebra.finiteType_of_fg (R := K) (M := G))

theorem countable_of_finiteGeneration {K : Type} [CommRing K]
    (hK : IsFinitelyGeneratedRing K) : Countable K := by
  obtain ⟨s, hs⟩ := hK
  have h := B0187.countable_subring_closure s.finite_toSet.countable
  rw [hs] at h
  let f : K → ↥(⊤ : Subring K) := fun x => ⟨x, Subring.mem_top _⟩
  have hf : Function.Injective f := fun _ _ he => congrArg Subtype.val he
  exact hf.countable

theorem hyperlinear_of_coefficients {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (hf : Function.Injective f)
    (h : IsHyperlinear (EL 3 (MonoidAlgebra L thompsonV))) :
    IsHyperlinear (EL 3 (MonoidAlgebra K thompsonV)) := by
  rw [B0062.EL_eq_elementaryGroup] at h ⊢
  let φ := MonoidAlgebra.mapRingHom thompsonV f
  have hφ : Function.Injective φ := MonoidAlgebra.map_injective f.toAddMonoidHom hf
  refine isHyperlinear_of_injective (elementaryGroupMap φ) ?_ h
  intro x y he
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply hφ
  exact congrArg (fun z : elementaryGroup (Fin 3) (MonoidAlgebra L thompsonV) =>
    z.val.val i j) he

theorem not_hyperlinear_groupRing (K : Type) [CommRing K] [Nontrivial K] :
    ¬ IsHyperlinear (EL 3 (MonoidAlgebra K thompsonV)) := by
  let n := ringChar K
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr CharP.ringChar_ne_one
  have : Countable (ZMod n) := ZMod.intCast_surjective.countable
  intro h
  have hh := hyperlinear_of_coefficients (ZMod.castHom (dvd_refl n) K)
    (ZMod.castHom_injective K) h
  exact centralizer_not_normal _ (normalCentralizer _ _ inferInstance
    (hasPropertyT_EL _ (B0062.isFinitelyGeneratedRing_zmod n _ thompsonV_fg))
    (hasPropertyT_half _ (B0062.isFinitelyGeneratedRing_zmod n _ thompsonHalf_fg))
    (isInfranormal_half _) hh)

theorem elementaryGroupObstruction : ElementaryGroupObstruction.{v,w} := by
  refine ⟨thompsonSofic.1, thompsonSofic.2, ?_⟩
  intro K _ _
  refine ⟨isInfranormal_half K, not_finite_iff_infinite.mp fun _ =>
    centralizer_not_normal K (normal_centralizer_of_finite (isInfranormal_half K)),
    centralizer_not_normal K, not_hyperlinear_groupRing K,
    exists_trivial_image (isInfranormal_half K) (centralizer_not_normal K), ?_,
    fun _ _ f hf => isLinearSofic_EL f hf isSofic_thompsonV⟩
  intro hK
  have := countable_of_finiteGeneration hK
  have hP := hasPropertyT_EL K (finiteGeneration_groupRing hK thompsonV_fg)
  have hH := hasPropertyT_half K (finiteGeneration_groupRing hK thompsonHalf_fg)
  exact ⟨inferInstance, fg_of_hasPropertyT hP, hP, fg_of_hasPropertyT hH, hH⟩

end B0191

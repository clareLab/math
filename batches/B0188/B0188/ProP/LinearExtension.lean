module

public import B0183.ProP.QuotientRank
public import B0183.ProP.QuotientEvaluation
public import B0176.LinearAlgebra.LinearSystem

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] {R : Type u} [CommRing R]
  {M : Type w} [AddCommGroup M] [Module R M]

theorem quotientEvaluation_groupElement (U : OpenNormalSubgroup G) (g : G) :
    quotientEvaluation R U (groupElement R g) = single (QuotientGroup.mk' U.toSubgroup g) 1 :=
  rfl

theorem quotientEvaluation_eq_of_le {U V : OpenNormalSubgroup G} (h : U ≤ V)
    {x y : completedGroupAlgebra G R}
    (he : quotientEvaluation R U x = quotientEvaluation R U y) :
    quotientEvaluation R V x = quotientEvaluation R V y := by
  rw [← quotientEvaluation_compatible R h, ← quotientEvaluation_compatible R h y, he]

theorem completedGroupAlgebra_induction (P : completedGroupAlgebra G R → Prop)
    (h : ∃ U : OpenNormalSubgroup G, ∀ x y, quotientEvaluation R U x = quotientEvaluation R U y →
      P x → P y)
    (h0 : P 0) (hg : ∀ g : G, P (groupElement R g))
    (ha : ∀ x y, P x → P y → P (x + y)) (hs : ∀ (r : R) x, P x → P (r • x))
    (x : completedGroupAlgebra G R) : P x := by
  obtain ⟨U, hU⟩ := h
  let z := quotientEvaluation R U x
  choose t ht using QuotientGroup.mk'_surjective U.toSubgroup
  refine hU (∑ c ∈ z.coeff.support, z.coeff c • groupElement R (t c)) x ?_ ?_
  · simp only [map_sum, map_smul, quotientEvaluation_groupElement, ht]
    exact (eq_sum_smul_single z).symm
  · exact Finset.sum_induction _ _ ha h0 fun c _ => hs _ _ (hg _)

def FactorsThroughQuotient (F : completedGroupAlgebra G R → M) : Prop :=
  ∃ U : OpenNormalSubgroup G, ∀ x y, quotientEvaluation R U x = quotientEvaluation R U y →
    F x = F y

theorem linearMap_ext_groupElement (F H : completedGroupAlgebra G R →ₗ[R] M)
    (hf : FactorsThroughQuotient F) (hh : FactorsThroughQuotient H)
    (he : ∀ g : G, F (groupElement R g) = H (groupElement R g)) : F = H := by
  obtain ⟨U, hu⟩ := hf
  obtain ⟨V, hv⟩ := hh
  apply LinearMap.ext
  refine completedGroupAlgebra_induction (fun x => F x = H x) ?_ (by simp) he ?_ ?_
  · refine ⟨U ⊓ V, fun x y h e => ?_⟩
    exact (hu x y (quotientEvaluation_eq_of_le inf_le_left h)).symm.trans
      (e.trans (hv x y (quotientEvaluation_eq_of_le inf_le_right h)))
  · intro x y hx hy
    simp [hx, hy]
  · intro r x hx
    simp [hx]

theorem exists_linearMap_at_quotient (f : G → M) (U : OpenNormalSubgroup G)
    (hf : ∀ g h : G, QuotientGroup.mk' U.toSubgroup g = QuotientGroup.mk' U.toSubgroup h →
      f g = f h) :
    ∃ F : completedGroupAlgebra G R →ₗ[R] M,
      (∀ a c, quotientEvaluation R U a = quotientEvaluation R U c → F a = F c) ∧
      ∀ g : G, F (groupElement R g) = f g := by
  choose t ht using QuotientGroup.mk'_surjective U.toSubgroup
  let L : MonoidAlgebra R (GroupQuotient U) →ₗ[R] M :=
    (Finsupp.linearCombination R (f ∘ t)).comp (coeffLinearEquiv R).toLinearMap
  refine ⟨L.comp (quotientEvaluation R U).toLinearMap,
    (fun x y e => congrArg L e), fun g => ?_⟩
  change Finsupp.linearCombination R (f ∘ t)
    (Finsupp.single (QuotientGroup.mk' U.toSubgroup g) (1 : R)) = f g
  rw [Finsupp.linearCombination_single, one_smul]
  exact hf _ _ (ht _)

theorem exists_linearMap_quotient (f : G → M) (U : OpenNormalSubgroup G)
    (hf : ∀ g h : G, QuotientGroup.mk' U.toSubgroup g = QuotientGroup.mk' U.toSubgroup h →
      f g = f h) :
    ∃ F : completedGroupAlgebra G R →ₗ[R] M, FactorsThroughQuotient F ∧
      ∀ g : G, F (groupElement R g) = f g := by
  obtain ⟨F, hc, hg⟩ := exists_linearMap_at_quotient (R := R) f U hf
  exact ⟨F, ⟨U, hc⟩, hg⟩

def IsQuotientContinuous
    (F : completedGroupAlgebra G R → completedGroupAlgebra G R) : Prop :=
  ∀ U : OpenNormalSubgroup G, FactorsThroughQuotient (quotientEvaluation R U ∘ F)

theorem exists_completedLinearMap (f : G → completedGroupAlgebra G R)
    (hf : ∀ U : OpenNormalSubgroup G, ∃ V : OpenNormalSubgroup G, ∀ g h : G,
      QuotientGroup.mk' V.toSubgroup g = QuotientGroup.mk' V.toSubgroup h →
        quotientEvaluation R U (f g) = quotientEvaluation R U (f h)) :
    ∃ F : completedGroupAlgebra G R →ₗ[R] completedGroupAlgebra G R,
      IsQuotientContinuous F ∧ ∀ g : G, F (groupElement R g) = f g := by
  choose V hv using hf
  choose L hl he using fun U =>
    exists_linearMap_quotient (R := R) (quotientEvaluation R U ∘ f) (V U) (hv U)
  have hc (U W : OpenNormalSubgroup G) (h : U ≤ W) :
      (quotientAlgebraMap R h).toLinearMap.comp (L U) = L W := by
    refine linearMap_ext_groupElement _ _ ?_ (hl W) ?_
    · obtain ⟨D, hd⟩ := hl U
      exact ⟨D, fun x y e => congrArg (quotientAlgebraMap R h) (hd x y e)⟩
    · intro g
      change quotientAlgebraMap R h (L U (groupElement R g)) = _
      rw [he, he]
      exact quotientEvaluation_compatible R h (f g)
  let F : completedGroupAlgebra G R →ₗ[R] completedGroupAlgebra G R :=
    { toFun := fun x => ⟨fun U => L U x, fun U W h => LinearMap.congr_fun (hc U W h) x⟩
      map_add' := fun x y => Subtype.ext (funext fun U => map_add (L U) x y)
      map_smul' := fun r x => Subtype.ext (funext fun U => map_smul (L U) r x) }
  exact ⟨F, hl, fun g => Subtype.ext (funext fun U => he U g)⟩

end B0188

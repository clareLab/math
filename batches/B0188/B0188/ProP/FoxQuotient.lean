module

public import B0188.ProP.FoxProduct
public import B0188.ProP.SectionCocycle
public import B0188.ProP.SectionQuotient

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G] {Q : Type z} [Group Q]
  {f : G →* Q} {t : Q →* G} {he : Function.RightInverse t f}
  {R : Type u} [Field R] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [CompactSpace f.ker] {p : ℕ} [Fact p.Prime] {X : Type w}
  {hp : (p : R) ∈ (⊥ : Ideal R)} {hG : IsProPGroup p G} {b : FreeProPBasis p f.ker X}

local notation "A" => completedGroupAlgebra G R

def quotientElement (R : Type u) [Field R] {W U : OpenNormalSubgroup G} (h : W ≤ U) :
    GroupQuotient W →* MonoidAlgebra R (GroupQuotient U) :=
  (MonoidAlgebra.of R (GroupQuotient U)).comp (quotientHom h)

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

include D in
theorem exists_sectionQuotient (ht : Continuous (t.comp f)) (U : OpenNormalSubgroup G)
    (J : Finset X) :
    ∃ W : OpenNormalSubgroup G, W ≤ U ∧ Nonempty (SectionQuotient f t W) ∧
      ∀ x ∈ J, ∀ a c : A, quotientEvaluation R W a = quotientEvaluation R W c →
        quotientEvaluation R U (D.deriv x a) = quotientEvaluation R U (D.deriv x c) := by
  classical
  choose V hv using fun x => D.continuous_deriv x U
  have hh : ∃ L : OpenNormalSubgroup G, L ≤ U ∧ ∀ x ∈ J, L ≤ V x := by
    induction J using Finset.induction_on with
    | empty => exact ⟨U, le_rfl, by simp⟩
    | @insert x J _ ih =>
      obtain ⟨L, hl, hJ⟩ := ih
      refine ⟨L ⊓ V x, inf_le_left.trans hl, fun y hy => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact inf_le_right
      · exact inf_le_left.trans (hJ y hy)
  obtain ⟨L, hl, hJ⟩ := hh
  have h := invariantSubgroup_le f t ht L
  exact ⟨_, h.trans hl, ⟨invariantSectionQuotient f t he ht L⟩, fun x hx a c e =>
    hv x a c (quotientEvaluation_eq_of_le (h.trans (hJ x hx)) e)⟩

theorem exists_quotientDerivative {U W : OpenNormalSubgroup G} (h : W ≤ U)
    (S : SectionQuotient f t W) (x : X) (u : A) (hu : D.proj u = u)
    (hc : ∀ a c : A, quotientEvaluation R W a = quotientEvaluation R W c →
      quotientEvaluation R U (D.deriv x a) = quotientEvaluation R U (D.deriv x c)) :
    ∃ d : GroupQuotient W → MonoidAlgebra R (GroupQuotient U),
      (∀ a : A, linearExtension R d (quotientEvaluation R W a) =
        quotientEvaluation R U (D.deriv x (a * u))) ∧
      ∀ g j, d (g * j) = d (g * S.proj j) + quotientElement R h g * d j := by
  choose l hl using QuotientGroup.mk'_surjective W.toSubgroup
  let d := fun y => quotientEvaluation R U (D.deriv x (groupElement R (l y) * u))
  have hr (a c : A) (e : quotientEvaluation R W a = quotientEvaluation R W c) :
      quotientEvaluation R U (D.deriv x (a * u)) =
        quotientEvaluation R U (D.deriv x (c * u)) :=
    hc _ _ (by rw [map_mul, map_mul, e])
  have hd (g : G) : d (QuotientGroup.mk' W.toSubgroup g) =
      quotientEvaluation R U (D.deriv x (groupElement R g * u)) := by
    apply hr
    rw [quotientEvaluation_groupElement, quotientEvaluation_groupElement, hl]
  refine ⟨d, ?_, ?_⟩
  · have eq := linearMap_ext_groupElement
      ((linearExtension R d).comp (quotientEvaluation R W).toLinearMap)
      ((quotientEvaluation R U).toLinearMap.comp ((D.deriv x).comp (LinearMap.mulRight R u)))
      ⟨W, fun _ _ e => congrArg (linearExtension R d) e⟩ ⟨W, hr⟩ (fun g => by
        change linearExtension R d (quotientEvaluation R W (groupElement R g)) = _
        rw [quotientEvaluation_groupElement, linearExtension_single]
        exact hd g)
    exact LinearMap.congr_fun eq
  · intro g j
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup g
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup j
    rw [S.proj_mk, ← map_mul, ← map_mul, hd, hd, hd, groupElement_mul,
      mul_assoc, D.deriv_mul, D.proj_mul, hu, D.proj_apply, map_add,
      map_mul (quotientEvaluation R U), groupElement_mul R y (t (f z)), mul_assoc]
    rfl

end FoxDerivatives

end B0188

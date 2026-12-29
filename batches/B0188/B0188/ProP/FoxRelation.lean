module

public import B0188.ProP.FoxAction
public import B0188.ProP.CocycleDimension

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

namespace FoxDerivatives

variable (D : FoxDerivatives f t he hp hG b)

variable {W U : OpenNormalSubgroup G} (h : W ≤ U) (S : SectionQuotient f t W)
  [Fintype (GroupQuotient W)] [Fintype S.proj.range]
  {a c : ℕ} {E : Type*} [AddCommGroup E] [Module R E]
  (M : Mat (completedGroupAlgebra G R) a c) (P : E →ₗ[R] Fin c → S.proj.range → R)
  (l : S.proj.range → Q) (hl : ∀ j, QuotientGroup.mk' W.toSubgroup (t (l j)) = j.val)


open LinearMap Module

include hl in
theorem exists_derivative_relation [FiniteDimensional R E] [CharP R p]
    (J : Finset X) (hc : ∀ x ∈ J, ∀ y z : A, quotientEvaluation R W y = quotientEvaluation R W z →
      quotientEvaluation R U (D.deriv x y) = quotientEvaluation R U (D.deriv x z)) :
    let N := M.map (quotientEvaluation R W)
    let B := MonoidAlgebra R (GroupQuotient U)
    let L := range (modelMap (leftRepresentation (quotientElement R h) R) N)
    let r := (regularMatrix N).rank
    let g := Fintype.card (GroupQuotient W)
    let q := Fintype.card S.proj.range
    r * q < g * finrank R E →
    ∃ e ≠ (0 : E), modelMap (translationRepresentation R S.proj.rangeRestrict) N (P e) = 0 ∧
      ∃ T : Submodule R ((Fin a → B) ⧸ L), (g * finrank R E - r * q) * finrank R T ≤
          (r * finrank R B - g * finrank R L) * finrank R E ∧
        ∀ x ∈ J, ∀ u : A, D.proj u = u → ∀ v : B,
          L.mkQ (fun i => quotientEvaluation R U (D.deriv x
            ((∑ j, M i j * ∑ q, P e j q • groupElement R (t (l q))) * u)) * v) ∈ T := by
  intro N B L r g q hr
  let ρ := leftRepresentation (quotientElement R h) R
  let π := S.proj.rangeRestrict
  let σ := S.proj.range.subtype
  obtain ⟨e, he, hz, ht⟩ := exists_cocycle_dimension_bound π ρ
    (inducedCocycleMap π σ (S.rightInverse he) ρ)
    (fun z => inducedCocycle_mul π σ (S.rightInverse he) ρ z.val z.property)
    N P (hG.isPGroup_quotient W) hr
  refine ⟨e, he, hz, _, ht, fun x hx u hu v => ?_⟩
  obtain ⟨Z, hZ⟩ := D.exists_cocycleAction h S M P l hl x u hu (hc x hx)
  refine ⟨Z v, ?_⟩
  apply congrArg L.mkQ
  exact funext (hZ e v)

end FoxDerivatives

end B0188

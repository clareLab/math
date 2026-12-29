module

public import B0188.ProP.FoxQuotient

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

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype (GroupQuotient W)] in
theorem quotientEvaluation_section_sum {I : Type*} [Fintype I] (r : I → GroupQuotient W)
    (y : I → G) (hy : ∀ q, QuotientGroup.mk' W.toSubgroup (y q) = r q)
    (z : Fin c → I → R) (i : Fin a) :
    (∑ j, (M.map (quotientEvaluation R W)) i j *
      ∑ q, z j q • single (r q) (1 : R)) =
    quotientEvaluation R W (∑ j, M i j * ∑ q, z j q • groupElement R (y q)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.map_apply, map_mul, map_sum]
  apply congrArg (fun z => quotientEvaluation R W (M i j) * z)
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, quotientEvaluation_groupElement, hy]

set_option maxHeartbeats 800000 in
include hl in
theorem exists_cocycleAction (x : X) (u : A) (hu : D.proj u = u)
    (hc : ∀ y z : A, quotientEvaluation R W y = quotientEvaluation R W z →
      quotientEvaluation R U (D.deriv x y) = quotientEvaluation R U (D.deriv x z)) :
    ∃ Z : MonoidAlgebra R (GroupQuotient U) →ₗ[R]
        kernelCocycles S.proj.rangeRestrict (leftRepresentation (quotientElement R h) R),
      ∀ e : E, ∀ v, ∀ i : Fin a,
      cocycleAction (inducedCocycleMap S.proj.rangeRestrict S.proj.range.subtype
        (S.rightInverse he) (leftRepresentation (quotientElement R h) R))
        (M.map (quotientEvaluation R W)) P (Z v) e i =
        quotientEvaluation R U (D.deriv x
          ((∑ j, M i j * ∑ q, P e j q • groupElement R (t (l q))) * u)) * v := by
  obtain ⟨d, hd, hm⟩ := D.exists_quotientDerivative h S x u hu hc
  let σ := S.proj.range.subtype
  let π := S.proj.rangeRestrict
  have hh : ∀ g j, d (g * j) = d (g * σ (π j)) + quotientElement R h g * d j := hm
  refine ⟨sectionCocycle π σ (quotientElement R h) d R hh, fun e v i => ?_⟩
  rw [cocycleAction_sectionCocycle π σ (S.rightInverse he) (quotientElement R h) d hh,
    ← hd]
  apply congrArg (fun z => linearExtension R d z * v)
  exact quotientEvaluation_section_sum M σ (fun j => t (l j)) hl (P e) i

end FoxDerivatives

end B0188

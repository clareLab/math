module

public import B0188.ProP.MagnusCoefficients
public import B0176.Series.Generation

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra B0176.Series B0183.Series

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type w}
  {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] (hp : (p : R) ∈ I)
  (hG : IsProPGroup p G) (b : FreeProPBasis p G X) (U : OpenNormalSubgroup G) (x : X)

def magnusCocycle (g : G) : MonoidAlgebra R (GroupQuotient U) :=
  quotientSeriesEval I hp hG b U (rightQuotient x (magnus I hp hG b g))

theorem magnusCocycle_mul (g h : G) :
    magnusCocycle I hp hG b U x (g * h) = magnusCocycle I hp hG b U x g +
      single (QuotientGroup.mk' U.toSubgroup g) 1 * magnusCocycle I hp hG b U x h := by
  have he : quotientSeriesEval I hp hG b U (magnus I hp hG b g) =
      single (QuotientGroup.mk' U.toSubgroup g) 1 := by
    change quotientSeriesEval I hp hG b U (magnusExpansion I hp hG b (groupElement R g)) = _
    rw [← quotientEvaluation_basisEvaluation, basisEvaluation_magnusExpansion]
    rfl
  unfold magnusCocycle
  rw [map_mul, rightQuotient_mul, map_add, map_mul, map_mul, he, magnus_constant,
    quotientSeriesEval_C, map_one, mul_one, add_comm]

theorem magnusCocycle_generator [DecidableEq X] (y : X) :
    magnusCocycle I hp hG b U x (b.generators y) = if x = y then 1 else 0 := by
  have he : rightQuotient x (1 + letter y : Series R X) = if x = y then 1 else 0 := by
    ext w
    cases w with
    | nil =>
      by_cases h : x = y <;> simp [coeff_rightQuotient, letter, B0176.Series.coeff_one, h, Ne.symm]
    | cons z w =>
      split <;> simp [coeff_rightQuotient, letter, B0176.Series.coeff_one]
  rw [magnusCocycle, magnus_generator, he]
  split <;> simp

theorem magnusCocycle_congr (n : ℕ) :
    ∃ V : OpenNormalSubgroup G, V ≤ U ∧ ∀ g h : G,
      QuotientGroup.mk' V.toSubgroup g = QuotientGroup.mk' V.toSubgroup h →
        magnusCocycle I hp hG b U x g - magnusCocycle I hp hG b U x h ∈ adicLevel I n := by
  classical
  let y := quotientFamily I hp hG b U
  choose L hl using fun w : List X => magnus_congr I hp hG b (w ++ [x]) n
  let W := (Finset.range (y.bound n)).biUnion (words y.support)
  obtain ⟨V, hv, hw⟩ := exists_le_forall_le U L W
  refine ⟨V, hv, fun g h he => ?_⟩
  unfold magnusCocycle
  rw [← map_sub]
  apply quotientSeriesEval_mem_adicLevel
  intro m hm w hmem
  have hle := hw w (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, hmem⟩)
  exact hl w g h (congrArg (quotientHom hle) he)

theorem exists_magnusCocycle_quotient (hI : I = ⊥) :
    ∃ V : OpenNormalSubgroup G, V ≤ U ∧ ∀ g h : G,
      QuotientGroup.mk' V.toSubgroup g = QuotientGroup.mk' V.toSubgroup h →
        magnusCocycle I hp hG b U x g = magnusCocycle I hp hG b U x h := by
  obtain ⟨V, hv, h⟩ := magnusCocycle_congr I hp hG b U x 1
  refine ⟨V, hv, fun g t he => sub_eq_zero.mp ?_⟩
  have hm := h g t he
  simpa [adicLevel, hI] using hm

end B0188

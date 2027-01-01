module

public import B0194.Analysis.CenterTrace
public import B0194.Groups.TorsionFree
public import B0194.Rank.IndependentColumns

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace
open scoped Classical

universe u

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

theorem centerDimension_injective (T : L2 (κ × G) →L[ℂ] L2 (ι × G))
    (ht : CommutesWithRightTranslations T) (hk : T.ker = ⊥) :
    centerDimension T.range.topologicalClosure.starProjection =
      Fintype.card κ • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  rw [centerDimension_range _ ht, centerDimension]
  have he (j : κ) : component j ((T.ker)ᗮ.starProjection (lp.single 2 (j, (1 : G)) 1)) =
      lp.single 2 (1 : G) 1 := by
    have hh : (lp.single 2 (j, (1 : G)) (1 : ℂ)) ∈ (T.ker)ᗮ := by
      intro y hy
      rw [hk, Submodule.mem_bot] at hy
      rw [hy, inner_zero_left]
    rw [Submodule.starProjection_eq_self_iff.mpr hh]
    refine lp.ext (funext fun g => ?_)
    change (lp.single 2 (j, (1 : G)) (1 : ℂ) : κ × G → ℂ) (j, g) =
      (lp.single 2 (1 : G) (1 : ℂ) : G → ℂ) g
    simp [lp.single_apply, Pi.single_apply]
  simp only [he, Finset.sum_const, Finset.card_univ]

theorem IntegralRanks.centerDimension_range (h : IntegralRanks G)
    (A : Matrix ι κ (MonoidAlgebra ℂ G)) :
    ∃ n : ℕ, vnRank A = n ∧
      centerDimension (opRange A).topologicalClosure.starProjection =
        n • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
  obtain ⟨J, _, B, hb, hk⟩ := h.exists_injective A
  refine ⟨Fintype.card J, ?_, ?_⟩
  · have he := vnRank_add_vnDim_ker' B
    rw [hk, vnDim_bot, add_zero] at he
    rw [← dim_closedRange, ← hb, dim_closedRange, he]
  · have he : (opRange A).topologicalClosure = (convolveCLM B).range.topologicalClosure := by
      rw [opRange_eq_range]
      exact congrArg Subtype.val hb.symm
    have hp : (opRange A).topologicalClosure.starProjection =
        (convolveCLM B).range.topologicalClosure.starProjection :=
      ContinuousLinearMap.ext (starProjection_eq_of_eq he)
    rw [hp]
    exact centerDimension_injective _ (convolveCLM_commutes B) hk

theorem IntegralRanks.centerValuedAtiyah (h : IntegralRanks G) (k : Subfield ℂ) :
    CenterValuedAtiyah k G := by
  intro m n A
  obtain ⟨r, _, he⟩ := h.centerDimension_range (A.map (toComplex k))
  unfold centerDimension at he
  have he' : (∑ i : Fin m, centerTrace (component i
        ((opRange (A.map (toComplex k))).topologicalClosure.starProjection
          (lp.single 2 (i, (1 : G)) 1)))) = r • centerTrace (lp.single 2 (1 : G) (1 : ℂ)) := by
    refine Eq.trans ?_ he
    congr!
  rw [he', Nat.cast_smul_eq_nsmul]
  apply AddSubgroup.sub_mem <;> apply AddSubgroup.nsmul_mem <;>
    apply AddSubgroup.subset_closure <;>
    refine ⟨⊥, MonoidAlgebra.single 1 1, inferInstance, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | intro g hg
      have hh := Finsupp.mem_support_iff.mp hg
      by_cases hg' : g = 1
      · exact hg'
      · simp [MonoidAlgebra.coeff_single, hg'] at hh
    | rw [MonoidAlgebra.single_mul_single, one_mul, one_mul]
    | intro g
      by_cases hg : g = 1
      · subst g
        simp [MonoidAlgebra.coeff_single]
      · simp [MonoidAlgebra.coeff_single, hg]
    | simp [vectorOf, toComplex, MonoidAlgebra.map_single, MonoidAlgebra.coeff_single,
        Finsupp.sum_single_index]

theorem indicableTreeAtiyah_iff_integral :
    Statements.IndicableTreeAtiyah.{u} ↔
      ∀ (H : Type u) [Group H] (T : TreeAction H),
        (∀ x, LocallyIndicable (T.stab x)) → IntegralRanks H := by
  constructor
  · exact fun h H _ T ht => (h H T ht).2.1
  · intro h H _ T ht
    have hh := h H T ht
    exact ⟨isTorsionFree_of_indicableStabilizers T ht, hh, hh.centerValuedAtiyah ⊤⟩

end B0194

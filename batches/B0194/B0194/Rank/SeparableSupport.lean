module

public import B0194.Rank.NormalSelection

@[expose] public noncomputable section

namespace B0194

open InvariantSubspace PPSubspace
open scoped Classical

universe u

variable {G ι : Type u} [Group G] [Fintype ι]

theorem selection_mem_of_finiteIndex {K : Subgroup G} [K.FiniteIndex]
    (X : InvariantSubspace ι G) (hx : ∀ x ∈ X.1, l2Select {p : ι × G | p.2 ∈ K} x ∈ X.1)
    (t : ℝ) :
    ∀ x ∈ (selection X t).1, l2Select {p : ι × G | p.2 ∈ K} x ∈ (selection X t).1 := by
  let H := K.normalCore
  have hk : H ≤ K := K.normalCore_le
  let := H.fintypeQuotientOfFiniteIndex
  obtain ⟨c, hc⟩ : ∃ c : G ⧸ H → G, ∀ x, ((c x : G) : G ⧸ H) = x :=
    ⟨fun x => x.out, QuotientGroup.out_eq'⟩
  let P : Finset (G ⧸ H) := Finset.univ
  have hp (x) : x ∈ P := Finset.mem_univ _
  let S := {p : (P × ι) × H | c p.1.1 ∈ K}
  have he (x : L2 (ι × G)) :
      l2Select S (cosetRestrict c hc P ι x) =
        cosetRestrict c hc P ι (l2Select {p : ι × G | p.2 ∈ K} x) := by
    refine lp.ext (funext fun p => ?_)
    rw [l2Select_apply, cosetRestrict_apply, l2Select_apply]
    have hm : (p.1.2, c p.1.1 * (p.2 : G)) ∈ {q : ι × G | q.2 ∈ K} ↔ c p.1.1 ∈ K :=
      K.mul_mem_cancel_right (hk p.2.2)
    by_cases h : c p.1.1 ∈ K
    · rw [Set.indicator_of_mem (show p ∈ S from h), Set.indicator_of_mem (hm.mpr h)]
      rfl
    · rw [Set.indicator_of_notMem (show p ∉ S from h), Set.indicator_of_notMem (mt hm.mp h)]
  have hs : CommutesWithRightTranslations (l2Select S) := by
    intro h y
    refine lp.ext (funext fun p => ?_)
    rw [l2Select_apply, rightTranslate_apply, l2Select_apply]
    by_cases h' : p ∈ S
    · rw [Set.indicator_of_mem h', Set.indicator_of_mem (show (p.1, p.2 * h) ∈ S from h')]
      rfl
    · rw [Set.indicator_of_notMem h', Set.indicator_of_notMem
        (show (p.1, p.2 * h) ∉ S from h')]
  have hf (q : P × ι) : (Function.support
      (l2Select S (lp.single 2 (q, 1) 1) : (P × ι) × H → ℂ)).Finite := by
    refine (Set.finite_singleton (q, 1)).subset fun p h => ?_
    by_contra hn
    apply h
    rw [l2Select_apply]
    by_cases h' : p ∈ S
    · rw [Set.indicator_of_mem h', lp.single_apply_ne _ _ _ (show p ≠ (q, 1) from hn)]
    · rw [Set.indicator_of_notMem h']
  obtain ⟨A, hA⟩ := exists_convolution_of_finite_columns _ hs hf
  let Y := cosetSpace c hc P hp X
  have ha : ∀ y ∈ Y.1, convolveCLM A y ∈ Y.1 := by
    intro y hy
    rw [← hA]
    change cosetExtend c hc P ι (l2Select S y) ∈ X.1
    rw [← cosetRestrict_cosetExtend c hc P ι y, he, cosetExtend_cosetRestrict c hc P hp]
    exact hx _ hy
  have hb := matrix_selection A (W := Y) (V := Y) ha t
  unfold Y at hb
  rw [selection_cosetSpace, ← hA] at hb
  intro x hx'
  have hy : cosetRestrict c hc P ι x ∈ (cosetSpace c hc P hp (selection X t)).1 := by
    change cosetExtend c hc P ι (cosetRestrict c hc P ι x) ∈ (selection X t).1
    rwa [cosetExtend_cosetRestrict c hc P hp]
  have h := hb _ hy
  change cosetExtend c hc P ι (l2Select S (cosetRestrict c hc P ι x)) ∈ (selection X t).1 at h
  rwa [he, cosetExtend_cosetRestrict c hc P hp] at h

end B0194

namespace B0194

open InvariantSubspace PPSubspace
open scoped Classical

universe u

variable {G H : Type u} [Group G] [Group H] {φ : H →* G} (hi : Function.Injective φ)
  {ι : Type u} [Fintype ι]

omit [Fintype ι] in
theorem select_induced_mem (K : Subgroup G) (hk : φ.range ≤ K) (W : InvariantSubspace ι H) :
    ∀ x ∈ (induced hi W).1, l2Select {p : ι × G | p.2 ∈ K} x ∈ (induced hi W).1 := by
  intro x hx g
  by_cases hg : g ∈ K
  · have he : homRestrict hi ι (rightTranslate g (l2Select {p : ι × G | p.2 ∈ K} x)) =
        homRestrict hi ι (rightTranslate g x) := by
      refine lp.ext (funext fun p => ?_)
      rw [homRestrict_apply, rightTranslate_apply, l2Select_apply]
      exact Set.indicator_of_mem (show (p.1, φ p.2 * g) ∈ {p : ι × G | p.2 ∈ K} from
        K.mul_mem (hk ⟨_, rfl⟩) hg) _
    rw [he]
    exact hx g
  · have he : homRestrict hi ι (rightTranslate g (l2Select {p : ι × G | p.2 ∈ K} x)) = 0 := by
      refine lp.ext (funext fun p => ?_)
      rw [homRestrict_apply, rightTranslate_apply, l2Select_apply]
      exact Set.indicator_of_notMem (show (p.1, φ p.2 * g) ∉ {p : ι × G | p.2 ∈ K} from
        mt (K.mul_mem_cancel_left (hk ⟨_, rfl⟩)).mp hg) _
    rw [he]
    exact W.1.zero_mem

theorem selection_induced_separable (hs : IsSeparableSubgroup φ.range)
    (W : InvariantSubspace ι H) (t : ℝ) :
    induced hi (restrictedSpace hi (selection (induced hi W) t)) =
      selection (induced hi W) t := by
  let X := selection (induced hi W) t
  apply induced_restrictedSpace
  intro a b g hg
  have he : ∃ K : Subgroup G, φ.range ≤ K ∧ K.FiniteIndex ∧ g ∉ K := by
    by_contra! h
    apply hg
    rw [hs]
    exact Subgroup.mem_iInf.mpr fun K => Subgroup.mem_iInf.mpr fun hK => h K hK.1 hK.2
  obtain ⟨K, hk, _, hn⟩ := he
  let f := fun p : ι × K => (p.1, (p.2 : G))
  have hf : Function.Injective f := subgroupEmbedding_injective K ι
  have hr : Set.range f = {p : ι × G | p.2 ∈ K} := by
    ext p
    exact ⟨by rintro ⟨q, rfl⟩; exact q.2.2, fun h => ⟨(p.1, ⟨p.2, h⟩), rfl⟩⟩
  have hm : ∀ x ∈ X.1, l2Select (Set.range f) x ∈ X.1 := by
    rw [hr]
    exact selection_mem_of_finiteIndex _ (select_induced_mem hi K hk W) t
  have hz := starProjection_fibreSpace f hf X.1 X.2.1 hm (lp.single 2 (a, 1) 1)
  rw [l2Extend_single] at hz
  change (X.1.topologicalClosure.starProjection (lp.single 2 (a, (1 : G)) 1) : ι × G → ℂ)
    (b, g) = 0
  have hz' : X.1.topologicalClosure.starProjection (lp.single 2 (a, (1 : G)) 1) =
      l2Extend f hf ((fibreSpace f hf X.1).topologicalClosure.starProjection
        (lp.single 2 (a, 1) 1)) := hz
  rw [hz']
  exact l2Extend_apply_of_not_mem f hf _ _ fun q h => hn (by
    have hh : (q.2 : G) = g := congrArg Prod.snd h
    rw [← hh]
    exact q.2.2)

end B0194

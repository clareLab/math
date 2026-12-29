module

public import B0188.ProP.QuotientLevel

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open MonoidAlgebra

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {p : ℕ} [Fact p.Prime] {X : Type} {R : Type u} [Field R]
  {H : Subgroup G} [CompactSpace H] {f : H →* Multiplicative ℤ_[p]}
  {t : Multiplicative ℤ_[p] →* H} [CompactSpace f.ker]
  {he : Function.RightInverse t f} {hp : (p : R) ∈ (⊥ : Ideal R)}
  {hH : IsProPGroup p H} {b : FreeProPBasis p f.ker X}
  {D : FoxDerivatives f t he hp hH b}


namespace FoxDerivatives

namespace Level

attribute [local instance] quotientFintype

variable {U : OpenNormalSubgroup G} (hu : U.toSubgroup ≤ H) (i : Level D U)
  [Fintype (G ⧸ H)] [DecidableEq (G ⧸ H)] [CharP R p]
  {n : ℕ} [NeZero n] (hn : p = n + 1) (ht : Continuous t)
  {a c : ℕ} (T : Mat (completedGroupAlgebra G R) a c)

variable (hG : IsProPGroup p G) (hf : Continuous (t.comp f)) (e : Fin H.index ≃ G ⧸ H)
  (N : Mat (completedGroupAlgebra H R) (a * H.index) (c * H.index))
  (J : Mat (completedGroupAlgebra H R) (c * H.index) (a * H.index))
  (hT : IsCosetRestriction H e T N) (hj : N * J * N = N)

include hG hf hT hj in
theorem exists_transition :
    ∃ (j : Level D U) (l : (j.rowDifferential T hu hn ht).complex.Transition
      (i.rowDifferential T hu hn ht).complex), l.Vanishes := by
  obtain ⟨W, Q, h, hw, hq, hv⟩ :=
    i.presentation.exists_vanishing_transition n hn ht hf hG i.subgroup
  let j : Level D U := ⟨W, hw.trans i.le, Q, hq⟩
  let τ := quotientHom hw
  have hc : ∀ g, quotientHom i.le (τ g) = quotientHom j.le g := by
    intro g
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup g
    rfl
  let l := h.inducedTransition n hn ht
  have hl : ∀ g x, l.map (j.action hu n g x) = i.action hu n (τ g) (l.map x) := by
    intro g x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup g
    exact LinearMap.congr_fun (i.presentation.inducedAction_refinement n h g) x
  let v := RowModule.transition (map_quotient T j.le) (j.equivariant hu hn ht)
    (map_quotient T i.le) (i.equivariant hu hn ht) τ l hc (map_quotient T hw) hl
  refine ⟨j, v.toTransition, v.toTransition_vanishes ?_⟩
  have hs : Function.Surjective (quotientHom j.le) := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective U.toSubgroup x
    exact ⟨QuotientGroup.mk' W.toSubgroup g, rfl⟩
  have hk : (quotientHom j.le).ker ≤ (quotientInclusion H W).range := by
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective W.toSubgroup x
    have hg : g ∈ U.toSubgroup := by rw [← QuotientGroup.eq_one_iff]; exact hx
    exact ⟨QuotientGroup.mk' (subgroupIntersection H W).toSubgroup ⟨g, hu hg⟩, rfl⟩
  let φ := quotientEvaluation R (subgroupIntersection H W)
  have heq := congrArg (fun M => M.map φ) hj
  rw [Matrix.map_mul, Matrix.map_mul, hT W (j.subgroup_le hu)] at heq
  exact RowModule.transition_vanishes (map_quotient T j.le) (j.equivariant hu hn ht)
    (map_quotient T i.le) (i.equivariant hu hn ht) τ hc (map_quotient T hw) l hl
    _ _ (cosetMap_bijective H W e (j.subgroup_le hu)) hs hk (J.map φ) heq hv

end Level

end FoxDerivatives

end B0188

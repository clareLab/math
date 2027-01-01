module

public import B0198.Cohomology.IntermediateRestriction
public import B0198.Cohomology.QuadraticSplittingTest
public import B0198.Cohomology.LocalNormObstruction

public section

namespace B0198.Cohomology

theorem splitting_after_restriction {K E L : Type} [Field K] [Field E] [Field L]
    {i : K →+* E} {f : AlgebraicClosure K →+* AlgebraicClosure E}
    {r : Localization (absoluteUnits K) (absoluteUnits E)}
    (hf : ExtendsEmbedding i f) (hr : InducedBy r f)
    {c : (absoluteUnits K).Two} (hc : IsTwoCocycle c)
    {j : E →+* L} (h : SplitsAt (j.comp i) c) : SplitsAt j (r.pull c) := by
  obtain ⟨e, he⟩ := extend_embedding j
  obtain ⟨s, hs, _⟩ := fieldLocalization E L j e he
  refine ⟨e, s, he, hs, ?_⟩
  let t : Localization (absoluteUnits K) (absoluteUnits L) := {
    res := r.res.comp s.res
    continuous := r.continuous.comp s.continuous
    incl := s.incl.comp r.incl
    equivariant := fun g x => (congrArg s.incl (r.equivariant (s.res g) x)).trans
      (s.equivariant g (r.incl x)) }
  apply embeddingIndependence K L _ c hc h (e.comp f) t
  · intro x
    rw [RingHom.comp_apply, hf, he, RingHom.comp_apply]
  · constructor
    · intro g x
      exact (congrArg e (hr.1 (s.res g) x)).trans (hs.1 g (f x))
    · intro x
      exact (hs.2 (r.incl x)).trans (congrArg e (hr.2 x))

theorem quadraticDescent : Statements.QuadraticDescent := by
  intro K _ _ H ho hi E _ c hc n hn hp hv
  obtain ⟨f, hf⟩ := extend_embedding (algebraMap K E)
  obtain ⟨r, hr, _⟩ := fieldLocalization K E _ _ hf
  by_cases hb : IsBoundary (r.pull c)
  · right
    have h := (intermediateRestriction K E c hc).mp ⟨f, r, hf, hr, hb⟩
    have eq : E.fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen ho⟩
    let J : Subgroup (absoluteUnits K).G := H
    apply quadraticSplittingTest K c hc J ho hi
    let J' : Subgroup (absoluteUnits K).G := E.fixingSubgroup
    have e : J' = J := eq
    rw [← e]
    exact h
  · left
    apply localNormObstruction E _ (r.pull_cocycle hc) n _ _ hb
    · simpa only [map_nsmul] using r.pull_boundary hn
    · exact ⟨fun p => splitting_after_restriction hf hr hc (hp p),
        fun v => splitting_after_restriction hf hr hc (hv v)⟩

end B0198.Cohomology

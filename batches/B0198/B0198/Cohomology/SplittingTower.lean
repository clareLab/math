module

public import B0198.Cohomology.FieldLocalization
public import B0198.Cohomology.Localization

public section

namespace B0198.Cohomology

def Localization.comp {X Y Z : DiscreteModule} (r : Localization X Y) (s : Localization Y Z) :
    Localization X Z where
  res := r.res.comp s.res
  continuous := r.continuous.comp s.continuous
  incl := s.incl.comp r.incl
  equivariant := by
    intro g x
    simp only [AddMonoidHom.comp_apply, MonoidHom.comp_apply, r.equivariant, s.equivariant]

theorem extend_embedding {K k : Type} [Field K] [Field k] (i : K →+* k) :
    ∃ f, ExtendsEmbedding i f := by
  let : Algebra K k := i.toAlgebra
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure k := IsAlgClosed.lift
  exact ⟨f.toRingHom, f.commutes⟩

theorem splittingTower : Statements.SplittingTower := by
  intro K k l _ _ _ i j c h
  obtain ⟨e, r, he, hr, hb⟩ := h
  obtain ⟨f, hf⟩ := extend_embedding j
  obtain ⟨s, hs, _⟩ := fieldLocalization k l j f hf
  refine ⟨f.comp e, r.comp s, ?_, ⟨?_, ?_⟩, s.pull_boundary hb⟩
  · intro x
    rw [RingHom.comp_apply, he, hf, RingHom.comp_apply]
  · intro g x
    exact (congrArg f (hr.1 (s.res g) x)).trans (hs.1 g (e x))
  · intro x
    exact (hs.2 (r.incl x)).trans (congrArg f (hr.2 x))

end B0198.Cohomology

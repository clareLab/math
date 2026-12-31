module

public import B0198.Cohomology.QuadraticDescent

public section

namespace B0198.Cohomology

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] {r : Localizations K}
  {c : (absoluteUnits K).Two}

theorem compatible_exists (K : Type) [Field K] [NumberField K] :
    ∃ r : Localizations K, Compatible r := by
  have aux (F : Type) [Field F] (i : K →+* F) :
      ∃ s : Localization (absoluteUnits K) (absoluteUnits F),
        ∃ f, ExtendsEmbedding i f ∧ InducedBy s f := by
    obtain ⟨f, hf⟩ := extend_embedding i
    obtain ⟨s, hs, _⟩ := fieldLocalization K F _ _ hf
    exact ⟨s, f, hf, hs⟩
  choose s hs using fun p : HeightOneSpectrum (𝓞 K) =>
    aux _ (algebraMap K (p.adicCompletion K))
  choose t ht using fun v : InfinitePlace K => aux _ (algebraMap K v.Completion)
  let r : Localizations K
    | .inl p => s p
    | .inr v => t v
  exact ⟨r, hs, ht⟩

theorem Compatible.finite_iff (h : Compatible r) (hc : IsTwoCocycle c)
    (p : HeightOneSpectrum (𝓞 K)) :
    IsBoundary ((r (.inl p)).pull c) ↔ SplitsAt (algebraMap K (p.adicCompletion K)) c := by
  obtain ⟨f, hf, hr⟩ := h.1 p
  exact ⟨fun hb => ⟨_, _, hf, hr, hb⟩,
    fun hs => embeddingIndependence K _ _ c hc hs f _ hf hr⟩

theorem Compatible.infinite_iff (h : Compatible r) (hc : IsTwoCocycle c)
    (v : InfinitePlace K) :
    IsBoundary ((r (.inr v)).pull c) ↔ SplitsAt (algebraMap K v.Completion) c := by
  obtain ⟨f, hf, hr⟩ := h.2 v
  exact ⟨fun hb => ⟨_, _, hf, hr, hb⟩,
    fun hs => embeddingIndependence K _ _ c hc hs f _ hf hr⟩

theorem Compatible.support_eq (h : Compatible r) (hc : IsTwoCocycle c) (a b : Kˣ)
    (test : ∀ (k : Type) [Field k] (i : K →+* k),
      SplitsAt i c ↔ ∃ x y : k, i b.val = x ^ 2 - i a.val * y ^ 2) :
    ramificationSet r c = normObstructions a b := by
  ext w
  cases w with
  | inl p => exact not_congr ((h.finite_iff hc p).trans (test _ _))
  | inr v => exact not_congr ((h.infinite_iff hc v).trans (test _ _))

omit [NumberField K] in
theorem splitting_of_restriction {F L : Type} [Field F] [Field L]
    {i : K →+* F} {f : AlgebraicClosure K →+* AlgebraicClosure F}
    {s : Localization (absoluteUnits K) (absoluteUnits F)}
    (hf : ExtendsEmbedding i f) (hs : InducedBy s f)
    {j : F →+* L} (h : SplitsAt j (s.pull c)) : SplitsAt (j.comp i) c := by
  obtain ⟨e, t, he, ht, hb⟩ := h
  let l : Localization (absoluteUnits K) (absoluteUnits L) := {
    res := s.res.comp t.res
    continuous := s.continuous.comp t.continuous
    incl := t.incl.comp s.incl
    equivariant := fun g x => (congrArg t.incl (s.equivariant (t.res g) x)).trans
      (t.equivariant g (s.incl x)) }
  refine ⟨e.comp f, l, ?_, ⟨?_, ?_⟩, hb⟩
  · intro x
    rw [RingHom.comp_apply, hf, he, RingHom.comp_apply]
  · intro g x
    exact (congrArg e (hs.1 (t.res g) x)).trans (ht.1 g (f x))
  · intro x
    exact (ht.2 (s.incl x)).trans (congrArg e (hs.2 x))

end B0198.Cohomology

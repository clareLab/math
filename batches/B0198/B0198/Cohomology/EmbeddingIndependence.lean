module

public import B0198.Cohomology.FieldLocalization
public import B0198.Cohomology.Conjugation

public section

namespace B0198.Cohomology

variable {K k : Type} [Field K] [Field k] {i : K →+* k}

theorem conjugate_embeddings {f h : AlgebraicClosure K →+* AlgebraicClosure k}
    (hf : ExtendsEmbedding i f) (hh : ExtendsEmbedding i h) :
    ∃ σ : Gal(AlgebraicClosure K/K), ∀ x, f (σ x) = h x := by
  let : Algebra K k := i.toAlgebra
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure k) := f.toAlgebra
  let : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure k) :=
    IsScalarTower.of_algebraMap_eq fun x => (hf x).symm
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure k := { h with commutes' := hh }
  exact ⟨j.restrictNormal' (AlgebraicClosure K), j.restrictNormal_commutes _⟩

theorem embeddingIndependence : Statements.EmbeddingIndependence := by
  intro K k _ _ i c hc h f s hf hs
  obtain ⟨e, r, he, hr, hb⟩ := h
  obtain ⟨σ, eq⟩ := conjugate_embeddings he hf
  refine conjugate_boundary (r := r) σ ?_ ?_ hc hb
  · intro g
    let τ : Gal(AlgebraicClosure k/k) := g
    apply AlgEquiv.ext
    intro x
    apply e.injective
    let u : Gal(AlgebraicClosure K/K) := s.res g
    let v : Gal(AlgebraicClosure K/K) := r.res g
    change e (σ (u x)) = e (v (σ x))
    rw [eq]
    exact (hs.1 g x).trans ((congrArg (fun y => τ y)
      (eq x).symm).trans (hr.1 g (σ x)).symm)
  · intro x
    apply unitValue_injective
    rw [hs.2, hr.2]
    exact (eq _).symm

end B0198.Cohomology

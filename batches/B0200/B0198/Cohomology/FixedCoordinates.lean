module

public import B0198.Cohomology.EmbeddingIndependence
public import B0198.Cohomology.NormDetection

public section

namespace B0198.Cohomology

open IntermediateField

variable {K k : Type} [Field K] [Field k]

theorem normForm_top [CharZero k] {a b : k}
    (h : NormForm (⊤ : Subgroup Gal(AlgebraicClosure k/k))
      (algebraMap k (AlgebraicClosure k) a) (algebraMap k (AlgebraicClosure k) b)) :
    ∃ x y : k, b = x ^ 2 - a * y ^ 2 := by
  obtain ⟨x, y, hx, hy, e⟩ := h
  rw [InfiniteGalois.fixedField_bot] at hx hy
  obtain ⟨u, rfl⟩ := mem_bot.mp hx
  obtain ⟨v, rfl⟩ := mem_bot.mp hy
  refine ⟨u, v, (algebraMap k (AlgebraicClosure k)).injective ?_⟩
  rw [map_sub, map_mul, map_pow, map_pow]
  exact e

theorem extend_intermediate (E : IntermediateField K (AlgebraicClosure K)) (i : E →+* k) :
    ∃ f : AlgebraicClosure K →+* AlgebraicClosure k,
      ExtendsEmbedding (i.comp (algebraMap K E)) f ∧
        ∀ x : E, f x.val = algebraMap k (AlgebraicClosure k) (i x) := by
  let : Algebra E k := i.toAlgebra
  let f : AlgebraicClosure K →ₐ[E] AlgebraicClosure k := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes (algebraMap K E x), f.commutes⟩

theorem restriction_mem [CharZero K] (H : Subgroup Gal(AlgebraicClosure K/K))
    (oh : IsOpen (H : Set Gal(AlgebraicClosure K/K))) (i : fixedField H →+* k)
    {f : AlgebraicClosure K →+* AlgebraicClosure k}
    {r : Localization (absoluteUnits K) (absoluteUnits k)} (hr : InducedBy r f)
    (hi : ∀ x : fixedField H, f x.val = algebraMap k (AlgebraicClosure k) (i x)) :
    ∀ g, r.res g ∈ H := by
  have eq : (fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen oh⟩
  intro g
  let σ : Gal(AlgebraicClosure K/K) := r.res g
  change σ ∈ H
  rw [← eq, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let τ : Gal(AlgebraicClosure k/k) := g
  apply f.injective
  exact (hr.1 g x).trans (by
    change τ (f x) = f x
    rw [show f x = _ from hi ⟨x, hx⟩, τ.commutes])

end B0198.Cohomology

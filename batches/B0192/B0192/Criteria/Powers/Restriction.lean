module

public import B0192.CrossedProduct.PowerBoundary

public section

namespace B0192

open MonoidAlgebra

universe u

variable {A B I J U V G Q k : Type u} [Group A] [Group B] [Group G] [Group Q] [Field k]

theorem exists_derivative_mapDomain (p : FreeGroup I →* A) (f : A →* G)
    (π : G →* Q) (hi : Function.Injective (π.comp f)) (d : FreeGroup I → MonoidAlgebra k A)
    (hd : ∀ a b, d (a * b) = d a + of k A (p a) * d b) :
    ∃ D : FreeGroup I → MonoidAlgebra k G,
      (∀ a b, D (a * b) = D a + of k G (f (p a)) * D b) ∧
        (∀ x, D x = 0 ↔ d x = 0) ∧ ∀ x, Set.InjOn π ↑(D x).coeff.support := by
  classical
  let r := mapDomainRingHom k f
  have hf : Function.Injective f := fun _ _ he => hi (congrArg π he)
  refine ⟨r ∘ d, ?_, ?_, ?_⟩
  · intro a b
    rw [Function.comp_apply, hd, map_add, map_mul,
      show r (of k A (p a)) = of k G (f (p a)) from mapDomain_single]
    rfl
  · intro x
    rw [Function.comp_apply]
    refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
    ext a
    have hh : (r (d x)).coeff (f a) = (d x).coeff a :=
      Finsupp.mapDomain_apply_of_injective hf (d x).coeff a
    rw [h] at hh
    exact hh.symm
  intro x a ha b hb he
  have hm (y) (hy : y ∈ (r (d x)).coeff.support) : ∃ z, f z = y := by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (s := (d x).coeff) (f := f) hy)
    exact ⟨z, hz⟩
  obtain ⟨a, rfl⟩ := hm _ ha
  obtain ⟨b, rfl⟩ := hm _ hb
  exact congrArg f (hi he)

theorem exists_derivative_sum (l : FreeGroup I →* FreeGroup (I ⊕ U))
    (r : FreeGroup U →* FreeGroup (I ⊕ U))
    (hl : ∀ a, l (FreeGroup.of a) = FreeGroup.of (Sum.inl a))
    (hr : ∀ b, r (FreeGroup.of b) = FreeGroup.of (Sum.inr b))
    (p : FreeGroup (I ⊕ U) →* G) (d : FreeGroup I → MonoidAlgebra k G)
    (e : FreeGroup U → MonoidAlgebra k G)
    (hd : ∀ a b, d (a * b) = d a + of k G (p (l a)) * d b)
    (he : ∀ a b, e (a * b) = e a + of k G (p (r a)) * e b) :
    ∃ D : FreeGroup (I ⊕ U) → MonoidAlgebra k G,
      (∀ a b, D (a * b) = D a + of k G (p a) * D b) ∧
        (∀ x, D (l x) = d x) ∧ ∀ y, D (r y) = e y := by
  obtain ⟨D, _, ho, hD⟩ := exists_fox_derivative (k := k) p
    (Sum.elim (d ∘ FreeGroup.of) (e ∘ FreeGroup.of))
  refine ⟨D, hD, ?_, ?_⟩
  · have hh : D ∘ l = d := by
      refine fox_derivative_ext (p := p.comp l) (k := k) ?_ hd ?_
      · intro a b
        simp only [Function.comp_apply, map_mul l, hD, MonoidHom.comp_apply]
      intro a
      rw [Function.comp_apply, hl, ho]
      rfl
    exact congrFun hh
  have hh : D ∘ r = e := by
    refine fox_derivative_ext (p := p.comp r) (k := k) ?_ he ?_
    · intro a b
      simp only [Function.comp_apply, map_mul r, hD, MonoidHom.comp_apply]
    intro a
    rw [Function.comp_apply, hr, ho]
    rfl
  exact congrFun hh

end B0192

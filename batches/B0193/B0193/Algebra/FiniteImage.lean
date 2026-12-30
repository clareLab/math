module

public import B0193.Algebra.PrimitiveRank

public section

namespace B0193

open LinearMap

variable {R A B C : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]

theorem finite_range_of_ker (f : A →ₗ[R] B) (g : A →ₗ[R] C) [Finite (range g)]
    (W : Submodule R B) [Finite W] (h : ∀ a, g a = 0 → f a ∈ W) :
    Finite (range f) := by
  classical
  obtain ⟨s, hs⟩ := Function.surjective_iff_hasRightInverse.mp g.surjective_rangeRestrict
  let u := fun z : range g × W => f (s z.1) + z.2.val
  have he : Set.range f ⊆ Set.range u := by
    rintro _ ⟨a, rfl⟩
    let x := g.rangeRestrict a
    have hg : g (s x) = g a := congrArg Subtype.val (hs x)
    refine ⟨(x, ⟨f (a - s x), h _ (by rw [map_sub, hg, sub_self])⟩), ?_⟩
    change f (s x) + f (a - s x) = _
    rw [map_sub, add_sub_cancel]
  exact (Set.finite_range u).subset he

theorem finite_range_of_quotient (f : A →ₗ[R] B) (P : Submodule R A)
    [Finite (A ⧸ P)] (h : P ≤ ker f) : Finite (range f) := by
  have hsur : Function.Surjective (P.liftQ f.rangeRestrict
      (show P ≤ ker f.rangeRestrict by rwa [ker_rangeRestrict])) := by
    rintro ⟨_, a, rfl⟩
    exact ⟨P.mkQ a, rfl⟩
  exact Finite.of_surjective _ hsur

theorem finite_of_range (f : A →ₗ[R] B) [Finite (range f)] (h : Function.Surjective f) :
    Finite B := by
  apply Finite.of_surjective (range f).subtype
  exact fun b => ⟨⟨b, h b⟩, rfl⟩

theorem finite_of_scalar (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    [Module (PadicInt p) M] [Module.Finite (PadicInt p) M]
    (a : PadicInt p) (ha : a ≠ 0) (h : ∀ x : M, a • x = 0) : Finite M := by
  by_contra hn
  have : Infinite M := ⟨hn⟩
  obtain ⟨x, hx⟩ := exists_nontorsion p (M := M)
  exact hx a ha (h x)

end B0193

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Topology.KrullDimension

@[expose] public noncomputable section

namespace B0081

universe u

open AlgebraicGeometry CategoryTheory Limits Polynomial

section Varieties

variable (k : Type u) [Field k]

def IsVariety : ObjectProperty (Over (Spec (.of k))) := fun X ↦
  LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom ∧ IsSeparated X.hom

instance : (IsVariety k).IsMonoidal where
  prop_unit := ⟨inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
    inferInstanceAs (QuasiCompact (𝟙 _)), inferInstanceAs (IsSeparated (𝟙 _))⟩
  prop_tensor X Y hX hY := by
    have := hX.1
    have := hX.2.1
    have := hX.2.2
    have := hY.1
    have := hY.2.1
    have := hY.2.2
    exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.fst X.hom Y.hom ≫ X.hom)),
      inferInstanceAs (QuasiCompact (pullback.fst X.hom Y.hom ≫ X.hom)),
      inferInstanceAs (IsSeparated (pullback.fst X.hom Y.hom ≫ X.hom))⟩

abbrev Variety : Type (u + 1) := (IsVariety k).FullSubcategory

def scissorRelations : Set (MonoidAlgebra ℤ (Skeleton (Variety k))) :=
  {x | ∃ (X Z U : Variety k) (i : Z ⟶ X) (j : U ⟶ X), IsClosedImmersion i.hom.left ∧
    IsOpenImmersion j.hom.left ∧ Set.range j.hom.left = (Set.range i.hom.left)ᶜ ∧
    x = MonoidAlgebra.of ℤ _ (toSkeleton X) - MonoidAlgebra.of ℤ _ (toSkeleton Z) -
      MonoidAlgebra.of ℤ _ (toSkeleton U)}

abbrev GrothendieckRing : Type (u + 1) :=
  MonoidAlgebra ℤ (Skeleton (Variety k)) ⧸ Ideal.span (scissorRelations k)

variable {k} in
def varietyClass (X : Variety k) : GrothendieckRing k :=
  Ideal.Quotient.mk _ (MonoidAlgebra.of ℤ _ (toSkeleton X))

def Variety.spec (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] : Variety k :=
  ⟨Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A))),
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance),
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k A)))),
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k A))))⟩

def lefschetzClass : GrothendieckRing k :=
  varietyClass (Variety.spec k k[X])

abbrev LocalizedGrothendieckRing : Type (u + 1) :=
  Localization.Away (lefschetzClass k)

def lefschetzUnit : (LocalizedGrothendieckRing k)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (lefschetzClass k)).unit

def dimensionFiltration (d : ℤ) : AddSubgroup (LocalizedGrothendieckRing k) :=
  AddSubgroup.closure {x | ∃ (X : Variety k) (n : ℤ) (e : ℕ),
    topologicalKrullDim X.obj.left ≤ e ∧ (e : ℤ) ≤ n - d ∧
    x = algebraMap _ _ (varietyClass X) * ↑(lefschetzUnit k ^ (-n))}

theorem dimensionFiltration_antitone : Antitone (dimensionFiltration k) := by
  intro d e hde
  apply AddSubgroup.closure_mono
  rintro x ⟨X, n, m, h₁, h₂, rfl⟩
  exact ⟨X, n, m, h₁, by omega, rfl⟩

def dimensionCompletion :
    AddSubgroup (∀ d : ℤ, LocalizedGrothendieckRing k ⧸ dimensionFiltration k d) where
  carrier := {f | ∀ d e (h : d ≤ e), QuotientAddGroup.map (dimensionFiltration k e)
    (dimensionFiltration k d) (AddMonoidHom.id _)
    (fun _ hx ↦ dimensionFiltration_antitone k h hx) (f e) = f d}
  add_mem' {f g} hf hg d e h := by
    rw [Pi.add_apply, map_add, hf d e h, hg d e h, Pi.add_apply]
  zero_mem' d e h := map_zero _
  neg_mem' {f} hf d e h := by
    rw [Pi.neg_apply, map_neg, hf d e h, Pi.neg_apply]

def completionMap : LocalizedGrothendieckRing k →+ dimensionCompletion k :=
  AddMonoidHom.codRestrict
    (AddMonoidHom.pi fun d ↦ QuotientAddGroup.mk' (dimensionFiltration k d)) _
    (fun _ _ _ _ ↦ rfl)

end Varieties

section Galois

variable (k : Type u) [Field k] (D : Type u) [Field D] [Algebra k D]

def IsomorphicPermutationModules (R : Type*) [CommRing R] (G : Type*) [Group G] (S T : Type*)
    [MulAction G S] [MulAction G T] : Prop :=
  ∃ e : MonoidAlgebra R S ≃ₗ[R] MonoidAlgebra R T, ∀ g : G,
    e.toLinearMap ∘ₗ Representation.ofMulAction R G S g =
      Representation.ofMulAction R G T g ∘ₗ e.toLinearMap

def equivariantMaps (S : Type u) [MulAction (D ≃ₐ[k] D) S] : Subalgebra k (S → D) where
  carrier := {f | ∀ (g : D ≃ₐ[k] D) (s : S), f (g • s) = g (f s)}
  mul_mem' {f h} hf hh g s := by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, hf g s, hh g s]
  add_mem' {f h} hf hh g s := by
    rw [Pi.add_apply, Pi.add_apply, map_add, hf g s, hh g s]
  algebraMap_mem' c g s := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgEquiv.commutes]

instance (S : Type u) [MulAction (D ≃ₐ[k] D) S] [Finite S] [FiniteDimensional k D] :
    Module.Finite k (equivariantMaps k D S) :=
  Module.Finite.of_injective (equivariantMaps k D S).val.toLinearMap Subtype.val_injective

def finiteEtaleScheme (S : Type u) [MulAction (D ≃ₐ[k] D) S] [Finite S]
    [FiniteDimensional k D] : Variety k :=
  Variety.spec k (equivariantMaps k D S)

end Galois

namespace Statements

/-- R0182 Monic annihilators for finite étale schemes with isomorphic integral permutation modules:
  for every field k, every finite Galois extension D/k with group G and all finite G-sets S, T with
  ℤ[S] ≅ ℤ[T] as ℤ[G]-modules, with X_S the spectrum of the k-algebra of G-equivariant maps S → D,
  the class u = [X_S] − [X_T] in the Grothendieck ring K_0(Var_k) of k-varieties satisfies
  Δ(𝕃)·u = 0 for some monic Δ ∈ ℤ[t], where 𝕃 is the class of the affine line, and the image of u in
  K_0(Var_k)[𝕃⁻¹] lies in every step of the dimension filtration -/
def MonicRelation : Prop :=
  ∀ (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D] [IsGalois k D]
    (S T : Type u) [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T] [Finite S] [Finite T],
    IsomorphicPermutationModules ℤ (D ≃ₐ[k] D) S T →
    let u := varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)
    (∃ Δ : ℤ[X], Δ.Monic ∧ aeval (lefschetzClass k) Δ * u = 0) ∧
      ∀ d : ℤ, algebraMap _ (LocalizedGrothendieckRing k) u ∈ dimensionFiltration k d

/-- R0183 Products of a difference of finite étale schemes with rationally isomorphic permutation
  modules and one with locally integrally isomorphic permutation modules vanish in the dimension
  completion: for every field k, every finite Galois extension D/k with group G and all finite
  G-sets S, T, S′, T′ with ℚ[S] ≅ ℚ[T] as ℚ[G]-modules and ℤ_p[S′] ≅ ℤ_p[T′] as ℤ_p[G]-modules for
  every prime p, with X_S the spectrum of the k-algebra of G-equivariant maps S → D, the classes
  u = [X_S] − [X_T] and u′ = [X_S′] − [X_T′] in the Grothendieck ring K_0(Var_k) of k-varieties
  satisfy Δ₁(𝕃)·u·u′ = 0 and Δ₂(𝕃)·|G|·u′ = 0 for some monic Δ₁, Δ₂ ∈ ℤ[t], where 𝕃 is the class of
  the affine line, and the images of u·u′ and |G|·u′ in K_0(Var_k)[𝕃⁻¹] map to zero in its
  completion for the dimension filtration -/
def RationalAndLocalEquivalence : Prop :=
  ∀ (k D : Type u) [Field k] [Field D] [Algebra k D] [FiniteDimensional k D] [IsGalois k D]
    (S T S' T' : Type u) [MulAction (D ≃ₐ[k] D) S] [MulAction (D ≃ₐ[k] D) T]
    [MulAction (D ≃ₐ[k] D) S'] [MulAction (D ≃ₐ[k] D) T'] [Finite S] [Finite T] [Finite S']
    [Finite T'],
    IsomorphicPermutationModules ℚ (D ≃ₐ[k] D) S T →
    (∀ (p : ℕ) [Fact p.Prime], IsomorphicPermutationModules (PadicInt p) (D ≃ₐ[k] D) S' T') →
    let u := varietyClass (finiteEtaleScheme k D S) - varietyClass (finiteEtaleScheme k D T)
    let u' := varietyClass (finiteEtaleScheme k D S') - varietyClass (finiteEtaleScheme k D T')
    (∃ Δ : ℤ[X], Δ.Monic ∧ aeval (lefschetzClass k) Δ * (u * u') = 0) ∧
    (∃ Δ : ℤ[X], Δ.Monic ∧ aeval (lefschetzClass k) Δ * (Nat.card (D ≃ₐ[k] D) • u') = 0) ∧
    completionMap k (algebraMap _ _ (u * u')) = 0 ∧
    completionMap k (algebraMap _ _ (Nat.card (D ≃ₐ[k] D) • u')) = 0

end Statements

end B0081

module

public import B0081.Variety.Basic
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

@[expose] public noncomputable section

namespace B0081

universe u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial TensorProduct

variable {k : Type u} [Field k]
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra k C] [Algebra.FiniteType k A] [Algebra.FiniteType k B] [Algebra.FiniteType k C]

variable (k) in
def specClass (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A] :
    GrothendieckRing k :=
  varietyClass (Variety.spec k A)

def Variety.specMap (φ : A →ₐ[k] B) : Variety.spec k B ⟶ Variety.spec k A :=
  ObjectProperty.homMk (Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact φ.comp_algebraMap))

theorem Variety.specMap_comp (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) :
    Variety.specMap ψ ≫ Variety.specMap φ = Variety.specMap (ψ.comp φ) := by
  ext : 1
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem Variety.specMap_id : Variety.specMap (AlgHom.id k A) = 𝟙 _ := by
  ext : 1
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (RingHom.id A)) = 𝟙 _
  rw [CommRingCat.ofHom_id, Spec.map_id]

def Variety.specIso (e : A ≃ₐ[k] B) : Variety.spec k A ≅ Variety.spec k B where
  hom := Variety.specMap e.symm.toAlgHom
  inv := Variety.specMap e.toAlgHom
  hom_inv_id := by
    rw [Variety.specMap_comp, show e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k A from
      AlgHom.ext fun x ↦ e.symm_apply_apply x, Variety.specMap_id]
  inv_hom_id := by
    rw [Variety.specMap_comp, show e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k B from
      AlgHom.ext fun x ↦ e.apply_symm_apply x, Variety.specMap_id]

theorem specClass_congr (e : A ≃ₐ[k] B) : specClass k A = specClass k B :=
  varietyClass_eq_of_iso (Variety.specIso e)

theorem range_specMap (φ : A →ₐ[k] B) :
    Set.range (Variety.specMap φ).hom.left = Set.range (PrimeSpectrum.comap φ.toRingHom) :=
  rfl

theorem specClass_eq_add_of_isLocalization (φ : A →ₐ[k] B) (hφ : Function.Surjective φ) (g : A)
    (hker : RingHom.ker φ = Ideal.span {g}) [Algebra A C] [IsScalarTower k A C]
    [IsLocalization.Away g C] :
    specClass k A = specClass k B + specClass k C := by
  refine varietyClass_scissor (Variety.specMap φ) (Variety.specMap (IsScalarTower.toAlgHom k A C))
    (IsClosedImmersion.spec_of_surjective _ hφ) (IsOpenImmersion.of_isLocalization g) ?_
  rw [range_specMap, range_specMap]
  change Set.range (PrimeSpectrum.comap (algebraMap A C)) =
    (Set.range (PrimeSpectrum.comap (φ : A →+* B)))ᶜ
  rw [PrimeSpectrum.localization_away_comap_range C g,
    range_comap_of_surjective B (φ : A →+* B) hφ, show RingHom.ker (φ : A →+* B) =
      Ideal.span {g} from hker, PrimeSpectrum.zeroLocus_span,
    PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

theorem specClass_basicOpen (g : A) :
    specClass k A = specClass k (A ⧸ Ideal.span {g}) + specClass k (Localization.Away g) :=
  specClass_eq_add_of_isLocalization (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
    g (Ideal.Quotient.mkₐ_ker k _)

theorem specClass_self : specClass k k = 1 := by
  have h : Variety.spec k k = 𝟙_ (Variety k) := by
    apply ObjectProperty.FullSubcategory.ext
    have h : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    change Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) = Over.mk (𝟙 _)
    rw [h]
  rw [specClass, h, varietyClass_unit]

theorem specClass_eq_zero [Subsingleton A] : specClass k A = 0 := by
  have : IsEmpty (Variety.spec k A).obj.left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum A))
  exact varietyClass_eq_zero _

theorem specClass_quotient_of_le_nilradical (I : Ideal A) (hI : I ≤ nilradical A) :
    specClass k (A ⧸ I) = specClass k A := by
  refine varietyClass_eq_of_isClosedImmersion_of_surjective
    (Variety.specMap (Ideal.Quotient.mkₐ k I))
    (IsClosedImmersion.spec_of_surjective _ (Ideal.Quotient.mkₐ_surjective k I)) ?_
  rw [← Set.range_eq_univ, range_specMap,
    range_comap_of_surjective _ _ (Ideal.Quotient.mkₐ_surjective k I)]
  refine Set.eq_univ_of_forall fun p x hx ↦ ?_
  have hx' : x ∈ I := by simpa using hx
  exact nilradical_le_prime p.asIdeal (hI hx')

theorem specClass_prod : specClass k (A × B) = specClass k A + specClass k B := by
  let := (RingHom.fst A B).toAlgebra
  have : IsScalarTower k (A × B) A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [specClass_eq_add_of_isLocalization (C := A) (AlgHom.snd k A B) Prod.snd_surjective (1, 0),
    add_comm]
  ext ⟨a, b⟩
  rw [RingHom.mem_ker, Ideal.mem_span_singleton']
  constructor
  · intro h
    have hb : b = 0 := h
    exact ⟨(a, 0), by simp [hb]⟩
  · rintro ⟨c, hc⟩
    rw [← hc]
    simp

instance : Algebra.FiniteType k (A ⊗[k] B) :=
  Algebra.FiniteType.trans (S := A) inferInstance inferInstance

theorem specClass_tensorProduct : specClass k (A ⊗[k] B) = specClass k A * specClass k B := by
  rw [specClass, specClass, specClass, ← varietyClass_tensor]
  refine varietyClass_eq_of_iso
    (ObjectProperty.isoMk _ (Over.isoMk (pullbackSpecIso k A B).symm ?_))
  change (pullbackSpecIso k A B).inv ≫ pullback.fst _ _ ≫ Spec.map _ = Spec.map _
  rw [pullbackSpecIso_inv_fst'_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq]

theorem specClass_polynomial : specClass k A[X] = specClass k A * lefschetzClass k := by
  rw [specClass_congr (polyEquivTensor k A), specClass_tensorProduct]
  rfl

theorem specClass_mvPolynomial (n : ℕ) :
    specClass k (MvPolynomial (Fin n) A) = lefschetzClass k ^ n * specClass k A := by
  induction n with
  | zero =>
    rw [specClass_congr ((MvPolynomial.isEmptyAlgEquiv A (Fin 0)).restrictScalars k), pow_zero,
      one_mul]
  | succ n ih =>
    rw [specClass_congr ((MvPolynomial.finSuccEquiv A n).restrictScalars k),
      specClass_polynomial, ih]
    ring

theorem topologicalKrullDim_spec_le_zero [Module.Finite k A] :
    topologicalKrullDim (Variety.spec k A).obj.left ≤ 0 := by
  change topologicalKrullDim (PrimeSpectrum A) ≤ 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : Ring.KrullDimLE 0 A := Ring.KrullDimLE.mk₀ fun I _ ↦ inferInstance
  exact_mod_cast Ring.krullDimLE_iff.mp inferInstance

end B0081

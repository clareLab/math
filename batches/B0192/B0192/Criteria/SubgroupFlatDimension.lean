module

public import B0192.Criteria.ScalarExtension
public import B0192.CrossedProduct.CosetComponent

public section

namespace B0192

universe u

variable {R S D I J : Type u} [Ring R] [Ring S] [DivisionRing D]

theorem HasRightFlatDimensionLEOne.restrictScalars (φ : S →+* D)
    (h : HasRightFlatDimensionLEOne φ) (p : R →+* S)
    (hp : ∀ (A B : Type u) (f : (A →₀ R) →ₗ[R] (B →₀ R)),
      (freeScalarExtension p f).ker = Submodule.span S (freeInclusion p '' (f.ker : Set _))) :
    HasRightFlatDimensionLEOne (φ.comp p) := by
  intro I J L g f hg
  have he : (freeScalarExtension p g).range = (freeScalarExtension p f).ker := by
    rw [freeScalarExtension_range, hg, hp]
  refine le_antisymm ?_ (span_ker_le_freeScalarExtension _ g)
  rw [← freeScalarExtension_comp, h _ _ _ _ _ he, hp]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ Submodule.span S (freeInclusion p '' (g.ker : Set _)) at hx
  change freeInclusion φ x ∈ Submodule.span D (freeInclusion (φ.comp p) '' (g.ker : Set _))
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, hz, rfl⟩ := hy
    rw [freeInclusion_comp]
    exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

theorem freeScalarExtension_component (p : R →+* S) (c : S →+ R)
    (hc : ∀ s r, c (s * p r) = c s * r) (g : (I →₀ R) →ₗ[R] (J →₀ R)) (x : I →₀ S) :
    (freeScalarExtension p g x).mapRange c (map_zero c) = g (x.mapRange c (map_zero c)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Finsupp.mapRange_add (map_add c), hx, hy,
      Finsupp.mapRange_add (map_add c), map_add]
  | single i s =>
    have he : g (Finsupp.single i (c s)) = c s • g (Finsupp.single i 1) := by
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [freeScalarExtension_single, Finsupp.mapRange_single, he]
    ext j
    exact hc s _

theorem HasRightFlatDimensionLEOne.comp_of_inverse (φ : S →+* D)
    (h : HasRightFlatDimensionLEOne φ) (p : R →+* S) (q : S →+* R)
    (hl : Function.LeftInverse q p) (hr : Function.RightInverse q p) :
    HasRightFlatDimensionLEOne (φ.comp p) := by
  apply HasRightFlatDimensionLEOne.restrictScalars φ h p
  intro A B g
  refine le_antisymm ?_ (span_ker_le_freeScalarExtension p g)
  intro x hx
  let c := q.toAddMonoidHom
  have he := freeScalarExtension_component p c (fun s r =>
    (map_mul q s (p r)).trans (congrArg (q s * ·) (hl r))) g x
  rw [LinearMap.mem_ker.mp hx] at he
  simp only [Finsupp.mapRange_zero] at he
  refine Submodule.subset_span ⟨_, LinearMap.mem_ker.mpr he.symm, ?_⟩
  ext i
  exact hr (x i)

open MonoidAlgebra

variable {G H k : Type u} [Group G] [Group H] [Field k]

theorem HasRightFlatDimensionLEOne.subgroup (φ : MonoidAlgebra k G →+* D)
    (h : HasRightFlatDimensionLEOne φ) (A : Subgroup G) :
    HasRightFlatDimensionLEOne (φ.comp (mapDomainRingHom k A.subtype)) := by
  classical
  let p := mapDomainRingHom k A.subtype
  apply HasRightFlatDimensionLEOne.restrictScalars φ h p
  intro I J g
  refine le_antisymm ?_ (span_ker_le_freeScalarExtension p g)
  intro x hx
  let y (a : G) := x.mapRange (cosetComponent A a) (map_zero _)
  have hy (a : G) : y a ∈ g.ker := by
    have he := freeScalarExtension_component p (cosetComponent A a)
      (cosetComponent_mul A a) g x
    rw [LinearMap.mem_ker.mp hx, Finsupp.mapRange_zero] at he
    exact he.symm
  obtain ⟨s, hs⟩ := exists_coset_decomposition A (fun i : x.support => x i.val)
  have he : x = ∑ a ∈ s, single a.out (1 : k) • freeInclusion p (y a.out) := by
    ext1 i
    rw [Finsupp.finsetSum_apply]
    change x i = ∑ a ∈ s, single a.out (1 : k) * p (cosetComponent A a.out (x i))
    by_cases hi : i ∈ x.support
    · exact (hs ⟨i, hi⟩).symm
    simp [Finsupp.notMem_support_iff.mp hi]
  rw [he]
  exact Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hy a.out, rfl⟩)

theorem mapDomainRingHom_comp_inverse (e : H ≃* G) :
    Function.LeftInverse (mapDomainRingHom k e.symm.toMonoidHom)
      (mapDomainRingHom k e.toMonoidHom) := by
  intro x
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g a =>
    change mapDomain e.symm.toMonoidHom (mapDomain e.toMonoidHom (single g a)) = _
    rw [mapDomain_single, mapDomain_single, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

theorem HasRightFlatDimensionLEOne.of_injective (φ : MonoidAlgebra k G →+* D)
    (h : HasRightFlatDimensionLEOne φ) (f : H →* G) (hf : Function.Injective f) :
    HasRightFlatDimensionLEOne (φ.comp (mapDomainRingHom k f)) := by
  let e := MonoidHom.ofInjective hf
  have he : mapDomainRingHom k f =
      (mapDomainRingHom k f.range.subtype).comp (mapDomainRingHom k e.toMonoidHom) := by
    apply RingHom.ext
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g a =>
      change mapDomain f (single g a) =
        mapDomain f.range.subtype (mapDomain e.toMonoidHom (single g a))
      rw [mapDomain_single, mapDomain_single, mapDomain_single]
      rfl
  rw [he]
  exact HasRightFlatDimensionLEOne.comp_of_inverse _
    (HasRightFlatDimensionLEOne.subgroup φ h f.range)
    _ _ (mapDomainRingHom_comp_inverse e) (mapDomainRingHom_comp_inverse e.symm)

theorem subgroupFlatDimension : SubgroupFlatDimension.{u} := by
  intro G k D _ _ _ H φ h B ψ he
  apply HasRightFlatDimensionLEOne.of_comp ψ B.subtype
  have hh : B.subtype.comp ψ = φ.comp (mapDomainRingHom k H.subtype) := by
    apply RingHom.ext
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g a =>
      change (ψ (single g a) : D) = φ (mapDomain H.subtype (single g a))
      rw [mapDomain_single]
      exact he g a
  rw [hh]
  exact HasRightFlatDimensionLEOne.subgroup φ h H


end B0192

module

public import B0081.Statements.Main
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Group.Action.Sum

@[expose] public noncomputable section

namespace B0081

open Module

variable {R : Type*} [CommRing R] {G : Type*} [Group G]

section Finsupp

variable {X Y : Type*} [MulAction G X] [MulAction G Y]

variable (R G X Y) in
def IsEquivariantFinsupp (E : (X →₀ R) →ₗ[R] (Y →₀ R)) : Prop :=
  ∀ g : G, E ∘ₗ Finsupp.lmapDomain R R (g • · : X → X) =
    Finsupp.lmapDomain R R (g • · : Y → Y) ∘ₗ E

theorem isomorphicPermutationModules_iff :
    IsomorphicPermutationModules R G X Y ↔
      ∃ E : (X →₀ R) ≃ₗ[R] (Y →₀ R), IsEquivariantFinsupp R G X Y E.toLinearMap := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨(MonoidAlgebra.coeffLinearEquiv R).symm.trans
      (e.trans (MonoidAlgebra.coeffLinearEquiv R)), fun g ↦ ?_⟩
    refine Finsupp.lhom_ext fun x r ↦ ?_
    have h := LinearMap.congr_fun (he g) ((MonoidAlgebra.coeffLinearEquiv R).symm
      (Finsupp.single x r))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.ofMulAction_def,
      LinearEquiv.apply_symm_apply] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply]
    rw [h, LinearEquiv.apply_symm_apply]
  · rintro ⟨E, hE⟩
    refine ⟨(MonoidAlgebra.coeffLinearEquiv R).trans
      (E.trans (MonoidAlgebra.coeffLinearEquiv R).symm), fun g ↦ ?_⟩
    refine LinearMap.ext fun v ↦ ?_
    have h := LinearMap.congr_fun (hE g) (MonoidAlgebra.coeffLinearEquiv R v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      Representation.ofMulAction_def, LinearEquiv.apply_symm_apply, h]

theorem isEquivariantFinsupp_symm {E : (X →₀ R) ≃ₗ[R] (Y →₀ R)}
    (hE : IsEquivariantFinsupp R G X Y E.toLinearMap) :
    IsEquivariantFinsupp R G Y X E.symm.toLinearMap := by
  intro g
  refine LinearMap.ext fun v ↦ E.injective ?_
  have := LinearMap.congr_fun (hE g) (E.symm v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
  exact this.symm

end Finsupp

variable {X Y Z : Type*} [MulAction G X] [MulAction G Y] [MulAction G Z]

theorem IsomorphicPermutationModules.refl : IsomorphicPermutationModules R G X X :=
  ⟨LinearEquiv.refl R _, fun _ ↦ rfl⟩

theorem IsomorphicPermutationModules.symm (h : IsomorphicPermutationModules R G X Y) :
    IsomorphicPermutationModules R G Y X := by
  obtain ⟨E, hE⟩ := isomorphicPermutationModules_iff.mp h
  exact isomorphicPermutationModules_iff.mpr ⟨E.symm, isEquivariantFinsupp_symm hE⟩

theorem IsomorphicPermutationModules.trans (h : IsomorphicPermutationModules R G X Y)
    (h' : IsomorphicPermutationModules R G Y Z) : IsomorphicPermutationModules R G X Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun g ↦ LinearMap.ext fun v ↦ ?_⟩
  have h1 := LinearMap.congr_fun (he g) v
  have h2 := LinearMap.congr_fun (he' g) (e v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply, h1, h2]

theorem isomorphicPermutationModules_of_equiv (e : X ≃ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = g • e x) : IsomorphicPermutationModules R G X Y := by
  refine isomorphicPermutationModules_iff.mpr ⟨Finsupp.domLCongr e, fun g ↦ ?_⟩
  refine Finsupp.lhom_ext fun x r ↦ ?_
  simp [Finsupp.domLCongr_apply, Finsupp.equivMapDomain_single, he]

section Sum

variable {X₁ X₂ Y₁ Y₂ : Type*} [MulAction G X₁] [MulAction G X₂] [MulAction G Y₁]
  [MulAction G Y₂]

def sumLinearMap (E₁ : (X₁ →₀ R) →ₗ[R] (Y₁ →₀ R)) (E₂ : (X₂ →₀ R) →ₗ[R] (Y₂ →₀ R)) :
    (X₁ ⊕ X₂ →₀ R) →ₗ[R] (Y₁ ⊕ Y₂ →₀ R) :=
  Finsupp.linearCombination R (Sum.elim
    (fun x ↦ Finsupp.lmapDomain R R Sum.inl (E₁ (Finsupp.single x 1)))
    (fun x ↦ Finsupp.lmapDomain R R Sum.inr (E₂ (Finsupp.single x 1))))

theorem sumLinearMap_comp_inl (E₁ : (X₁ →₀ R) →ₗ[R] (Y₁ →₀ R))
    (E₂ : (X₂ →₀ R) →ₗ[R] (Y₂ →₀ R)) :
    sumLinearMap E₁ E₂ ∘ₗ Finsupp.lmapDomain R R Sum.inl =
      Finsupp.lmapDomain R R Sum.inl ∘ₗ E₁ := by
  refine Finsupp.lhom_ext fun x r ↦ ?_
  simp only [sumLinearMap, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, Sum.elim_inl]
  rw [← Finsupp.mapDomain_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem sumLinearMap_comp_inr (E₁ : (X₁ →₀ R) →ₗ[R] (Y₁ →₀ R))
    (E₂ : (X₂ →₀ R) →ₗ[R] (Y₂ →₀ R)) :
    sumLinearMap E₁ E₂ ∘ₗ Finsupp.lmapDomain R R Sum.inr =
      Finsupp.lmapDomain R R Sum.inr ∘ₗ E₂ := by
  refine Finsupp.lhom_ext fun x r ↦ ?_
  simp only [sumLinearMap, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.linearCombination_single, Sum.elim_inr]
  rw [← Finsupp.mapDomain_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem sumLinearMap_single_inl (E₁ : (X₁ →₀ R) →ₗ[R] (Y₁ →₀ R))
    (E₂ : (X₂ →₀ R) →ₗ[R] (Y₂ →₀ R)) (x : X₁) (r : R) :
    sumLinearMap E₁ E₂ (Finsupp.single (Sum.inl x) r) =
      Finsupp.mapDomain Sum.inl (E₁ (Finsupp.single x r)) := by
  have := LinearMap.congr_fun (sumLinearMap_comp_inl E₁ E₂) (Finsupp.single x r)
  simpa [Finsupp.mapDomain_single] using this

theorem sumLinearMap_single_inr (E₁ : (X₁ →₀ R) →ₗ[R] (Y₁ →₀ R))
    (E₂ : (X₂ →₀ R) →ₗ[R] (Y₂ →₀ R)) (x : X₂) (r : R) :
    sumLinearMap E₁ E₂ (Finsupp.single (Sum.inr x) r) =
      Finsupp.mapDomain Sum.inr (E₂ (Finsupp.single x r)) := by
  have := LinearMap.congr_fun (sumLinearMap_comp_inr E₁ E₂) (Finsupp.single x r)
  simpa [Finsupp.mapDomain_single] using this

theorem sumLinearMap_comp (E₁ : (X₁ →₀ R) →ₗ[R] (Y₁ →₀ R)) (E₂ : (X₂ →₀ R) →ₗ[R] (Y₂ →₀ R))
    (F₁ : (Y₁ →₀ R) →ₗ[R] (X₁ →₀ R)) (F₂ : (Y₂ →₀ R) →ₗ[R] (X₂ →₀ R)) :
    sumLinearMap F₁ F₂ ∘ₗ sumLinearMap E₁ E₂ = sumLinearMap (F₁ ∘ₗ E₁) (F₂ ∘ₗ E₂) := by
  refine Finsupp.lhom_ext fun x r ↦ ?_
  rcases x with x | x
  · simp only [LinearMap.comp_apply, sumLinearMap_single_inl]
    have := LinearMap.congr_fun (sumLinearMap_comp_inl F₁ F₂) (E₁ (Finsupp.single x r))
    simpa using this
  · simp only [LinearMap.comp_apply, sumLinearMap_single_inr]
    have := LinearMap.congr_fun (sumLinearMap_comp_inr F₁ F₂) (E₂ (Finsupp.single x r))
    simpa using this

theorem sumLinearMap_id :
    sumLinearMap (LinearMap.id : (X₁ →₀ R) →ₗ[R] _) (LinearMap.id : (X₂ →₀ R) →ₗ[R] _) =
      LinearMap.id := by
  refine Finsupp.lhom_ext fun x r ↦ ?_
  rcases x with x | x
  · rw [sumLinearMap_single_inl, LinearMap.id_apply, LinearMap.id_apply,
      Finsupp.mapDomain_single]
  · rw [sumLinearMap_single_inr, LinearMap.id_apply, LinearMap.id_apply,
      Finsupp.mapDomain_single]

theorem isomorphicPermutationModules_sum (h₁ : IsomorphicPermutationModules R G X₁ Y₁)
    (h₂ : IsomorphicPermutationModules R G X₂ Y₂) :
    IsomorphicPermutationModules R G (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) := by
  obtain ⟨E₁, hE₁⟩ := isomorphicPermutationModules_iff.mp h₁
  obtain ⟨E₂, hE₂⟩ := isomorphicPermutationModules_iff.mp h₂
  let E : (X₁ ⊕ X₂ →₀ R) ≃ₗ[R] (Y₁ ⊕ Y₂ →₀ R) := LinearEquiv.ofLinearMap
    (sumLinearMap E₁.toLinearMap E₂.toLinearMap) (sumLinearMap E₁.symm.toLinearMap
      E₂.symm.toLinearMap)
    (by rw [sumLinearMap_comp, LinearEquiv.comp_symm, LinearEquiv.comp_symm, sumLinearMap_id])
    (by rw [sumLinearMap_comp, LinearEquiv.symm_comp, LinearEquiv.symm_comp, sumLinearMap_id])
  refine isomorphicPermutationModules_iff.mpr ⟨E, fun g ↦ Finsupp.lhom_ext fun x r ↦ ?_⟩
  rcases x with x | x
  · have h := LinearMap.congr_fun (hE₁ g) (Finsupp.single x r)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] at h
    simp only [E, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Sum.smul_inl, sumLinearMap_single_inl,
      h, ← Finsupp.mapDomain_comp]
    rfl
  · have h := LinearMap.congr_fun (hE₂ g) (Finsupp.single x r)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single] at h
    simp only [E, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Sum.smul_inr, sumLinearMap_single_inr,
      h, ← Finsupp.mapDomain_comp]
    rfl

end Sum

section Prod

variable (A : Type*) [MulAction G A]

def prodLinearMap (E : (X →₀ R) →ₗ[R] (Y →₀ R)) : (A × X →₀ R) →ₗ[R] (A × Y →₀ R) :=
  Finsupp.linearCombination R fun p ↦
    Finsupp.lmapDomain R R (Prod.mk p.1) (E (Finsupp.single p.2 1))

theorem prodLinearMap_single (E : (X →₀ R) →ₗ[R] (Y →₀ R)) (a : A) (x : X) (r : R) :
    prodLinearMap A E (Finsupp.single (a, x) r) =
      Finsupp.mapDomain (Prod.mk a) (E (Finsupp.single x r)) := by
  simp only [prodLinearMap, Finsupp.linearCombination_single, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem prodLinearMap_comp_mk (E : (X →₀ R) →ₗ[R] (Y →₀ R)) (a : A) :
    prodLinearMap A E ∘ₗ Finsupp.lmapDomain R R (Prod.mk a) =
      Finsupp.lmapDomain R R (Prod.mk a) ∘ₗ E := by
  refine Finsupp.lhom_ext fun x r ↦ ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    prodLinearMap_single]

theorem prodLinearMap_comp (E : (X →₀ R) →ₗ[R] (Y →₀ R)) (F : (Y →₀ R) →ₗ[R] (Z →₀ R)) :
    prodLinearMap A F ∘ₗ prodLinearMap A E = prodLinearMap A (F ∘ₗ E) := by
  refine Finsupp.lhom_ext fun p r ↦ ?_
  obtain ⟨a, x⟩ := p
  have := LinearMap.congr_fun (prodLinearMap_comp_mk A F a) (E (Finsupp.single x r))
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply] at this
  simp only [LinearMap.comp_apply, prodLinearMap_single, this]

theorem prodLinearMap_id :
    prodLinearMap A (LinearMap.id : (X →₀ R) →ₗ[R] _) = LinearMap.id := by
  refine Finsupp.lhom_ext fun p r ↦ ?_
  obtain ⟨a, x⟩ := p
  rw [prodLinearMap_single, LinearMap.id_apply, LinearMap.id_apply, Finsupp.mapDomain_single]

theorem isomorphicPermutationModules_prod_left (h : IsomorphicPermutationModules R G X Y) :
    IsomorphicPermutationModules R G (A × X) (A × Y) := by
  obtain ⟨E, hE⟩ := isomorphicPermutationModules_iff.mp h
  let P : (A × X →₀ R) ≃ₗ[R] (A × Y →₀ R) := LinearEquiv.ofLinearMap
    (prodLinearMap A E.toLinearMap) (prodLinearMap A E.symm.toLinearMap)
    (by rw [prodLinearMap_comp, LinearEquiv.comp_symm, prodLinearMap_id])
    (by rw [prodLinearMap_comp, LinearEquiv.symm_comp, prodLinearMap_id])
  refine isomorphicPermutationModules_iff.mpr ⟨P, fun g ↦ Finsupp.lhom_ext fun p r ↦ ?_⟩
  obtain ⟨a, x⟩ := p
  have h := LinearMap.congr_fun (hE g) (Finsupp.single x r)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single] at h
  simp only [P, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_ofLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Prod.smul_mk, prodLinearMap_single, h,
    ← Finsupp.mapDomain_comp]
  rfl

end Prod

theorem card_eq_of_isomorphicPermutationModules [Nontrivial R] [Fintype X] [Fintype Y]
    (h : IsomorphicPermutationModules R G X Y) : Fintype.card X = Fintype.card Y := by
  obtain ⟨E, _⟩ := isomorphicPermutationModules_iff.mp h
  rw [← finrank_finsupp_self (R := R), ← finrank_finsupp_self (R := R), E.finrank_eq]

end B0081

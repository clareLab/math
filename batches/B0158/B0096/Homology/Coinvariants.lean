module

public import B0096.Homology.Homotopy
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace B0096

noncomputable section

open Finsupp

variable {k : Type*} [Field k] {H : Type*} [Group H]

section Action

variable {X Y : Type*} [MulAction H X] [MulAction H Y]

def actionMap (h : H) : (X →₀ k) →ₗ[k] (X →₀ k) :=
  lmapDomain k k (h • · : X → X)

theorem actionMap_single (h : H) (x : X) (c : k) :
    actionMap h (single x c) = single (h • x) c :=
  mapDomain_single

theorem actionMap_mul (g h : H) (v : X →₀ k) :
    actionMap (g * h) v = actionMap g (actionMap h v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c => simp only [actionMap_single, mul_smul]

def IsEquivariant (f : (X →₀ k) →ₗ[k] (Y →₀ k)) : Prop :=
  ∀ (h : H) (v : X →₀ k), f (actionMap h v) = actionMap h (f v)

theorem isEquivariant_of_single {f : (X →₀ k) →ₗ[k] (Y →₀ k)}
    (hf : ∀ (h : H) (x : X), f (single (h • x) 1) = actionMap h (f (single x 1))) :
    IsEquivariant (H := H) f := by
  intro h v
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c =>
    have e : (single x c : X →₀ k) = c • single x 1 := by rw [smul_single, smul_eq_mul, mul_one]
    rw [e]
    simp only [map_smul, actionMap_single, hf]

end Action

section Coinvariants

variable (Λ : Subgroup H) {X Y : Type*} [MulAction H X] [MulAction H Y]

def orbitProjection : (X →₀ k) →ₗ[k] (MulAction.orbitRel.Quotient Λ X →₀ k) :=
  lmapDomain k k (Quotient.mk _)

theorem orbitProjection_single (x : X) (c : k) :
    orbitProjection (k := k) Λ (single x c) = single (Quotient.mk _ x) c :=
  mapDomain_single

theorem orbitProjection_surjective :
    Function.Surjective (orbitProjection (k := k) Λ (X := X)) :=
  mapDomain_surjective Quotient.mk_surjective

theorem orbitProjection_actionMap {h : H} (hh : h ∈ Λ) (v : X →₀ k) :
    orbitProjection Λ (actionMap h v) = orbitProjection Λ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c =>
    rw [actionMap_single, orbitProjection_single, orbitProjection_single]
    congr 1
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨h, hh⟩, rfl⟩)

def descend (f : (X →₀ k) →ₗ[k] (Y →₀ k)) :
    (MulAction.orbitRel.Quotient Λ X →₀ k) →ₗ[k] (MulAction.orbitRel.Quotient Λ Y →₀ k) :=
  linearCombination k fun o => orbitProjection Λ (f (single o.out 1))

theorem descend_orbitProjection {f : (X →₀ k) →ₗ[k] (Y →₀ k)} (hf : IsEquivariant (H := H) f)
    (v : X →₀ k) : descend Λ f (orbitProjection Λ v) = orbitProjection Λ (f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single x c =>
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Λ X) x)))
    rw [orbitProjection_single]
    simp only [descend, linearCombination_single]
    have hg' : (g : H) • x = (Quotient.mk (MulAction.orbitRel Λ X) x).out := hg
    rw [← hg', ← actionMap_single, hf, orbitProjection_actionMap Λ g.2,
      ← map_smul, ← map_smul, smul_single, smul_eq_mul, mul_one]

end Coinvariants

section Complexes

variable (Λ : Subgroup H)

theorem isChainMap_descend {A B : ℕ → Type*} [∀ n, MulAction H (A n)] [∀ n, MulAction H (B n)]
    {a : ∀ n, (A (n + 1) →₀ k) →ₗ[k] (A n →₀ k)} {b : ∀ n, (B (n + 1) →₀ k) →ₗ[k] (B n →₀ k)}
    {φ : ∀ n, (A n →₀ k) →ₗ[k] (B n →₀ k)} (ha : ∀ n, IsEquivariant (H := H) (a n))
    (hb : ∀ n, IsEquivariant (H := H) (b n)) (hφ : ∀ n, IsEquivariant (H := H) (φ n))
    (hab : IsChainMap a b φ) :
    IsChainMap (fun n => descend Λ (a n)) (fun n => descend Λ (b n))
      (fun n => descend Λ (φ n)) := by
  intro m
  refine LinearMap.ext fun v => ?_
  obtain ⟨w, rfl⟩ := orbitProjection_surjective Λ v
  simp only [LinearMap.comp_apply]
  rw [descend_orbitProjection Λ (ha m), descend_orbitProjection Λ (hφ m),
    descend_orbitProjection Λ (hφ (m + 1)), descend_orbitProjection Λ (hb m), hab.apply]

theorem isChainHomotopy_descend {A B : ℕ → Type*} [∀ n, MulAction H (A n)]
    [∀ n, MulAction H (B n)] {a : ∀ n, (A (n + 1) →₀ k) →ₗ[k] (A n →₀ k)}
    {φ : ∀ n, (A n →₀ k) →ₗ[k] (B n →₀ k)} {ψ : ∀ n, (B n →₀ k) →ₗ[k] (A n →₀ k)}
    {E : ∀ n, (A n →₀ k) →ₗ[k] (A (n + 1) →₀ k)} (ha : ∀ n, IsEquivariant (H := H) (a n))
    (hφ : ∀ n, IsEquivariant (H := H) (φ n)) (hψ : ∀ n, IsEquivariant (H := H) (ψ n))
    (hE : ∀ n, IsEquivariant (H := H) (E n))
    (hh : IsChainHomotopy a a (fun n => (ψ n).comp (φ n)) (fun _ => LinearMap.id) E) :
    IsChainHomotopy (fun n => descend Λ (a n)) (fun n => descend Λ (a n))
      (fun n => (descend Λ (ψ n)).comp (descend Λ (φ n))) (fun _ => LinearMap.id)
      (fun n => descend Λ (E n)) := by
  constructor
  · intro v
    obtain ⟨w, rfl⟩ := orbitProjection_surjective Λ v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [descend_orbitProjection Λ (hφ 0), descend_orbitProjection Λ (hψ 0),
      descend_orbitProjection Λ (hE 0), descend_orbitProjection Λ (ha 0), ← map_sub]
    congr 1
    exact hh.1 w
  · intro m v
    obtain ⟨w, rfl⟩ := orbitProjection_surjective Λ v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [descend_orbitProjection Λ (hφ (m + 1)), descend_orbitProjection Λ (hψ (m + 1)),
      descend_orbitProjection Λ (hE (m + 1)), descend_orbitProjection Λ (ha (m + 1)),
      descend_orbitProjection Λ (ha m), descend_orbitProjection Λ (hE m), ← map_sub,
      ← map_add]
    congr 1
    exact hh.2 m w

theorem betti_descend_eq_of_homotopyEquiv {Ξ Θ : ℕ → Type*} [∀ n, MulAction H (Ξ n)]
    [∀ n, MulAction H (Θ n)]
    {d : ∀ n, (Ξ (n + 1) →₀ k) →ₗ[k] (Ξ n →₀ k)} {d' : ∀ n, (Θ (n + 1) →₀ k) →ₗ[k] (Θ n →₀ k)}
    {κ : ∀ n, (Ξ n →₀ k) →ₗ[k] (Θ n →₀ k)} {μ : ∀ n, (Θ n →₀ k) →ₗ[k] (Ξ n →₀ k)}
    {D : ∀ n, (Ξ n →₀ k) →ₗ[k] (Ξ (n + 1) →₀ k)} {D' : ∀ n, (Θ n →₀ k) →ₗ[k] (Θ (n + 1) →₀ k)}
    (hd : ∀ n, IsEquivariant (H := H) (d n)) (hd' : ∀ n, IsEquivariant (H := H) (d' n))
    (hκe : ∀ n, IsEquivariant (H := H) (κ n)) (hμe : ∀ n, IsEquivariant (H := H) (μ n))
    (hDe : ∀ n, IsEquivariant (H := H) (D n)) (hD'e : ∀ n, IsEquivariant (H := H) (D' n))
    (hκ : IsChainMap d d' κ) (hμ : IsChainMap d' d μ)
    (hD : IsChainHomotopy d d (fun n => (μ n).comp (κ n)) (fun _ => LinearMap.id) D)
    (hD' : IsChainHomotopy d' d' (fun n => (κ n).comp (μ n)) (fun _ => LinearMap.id) D')
    (n : ℕ) :
    betti (C := fun n => MulAction.orbitRel.Quotient Λ (Ξ n) →₀ k) (fun n => descend Λ (d n)) n =
      betti (C := fun n => MulAction.orbitRel.Quotient Λ (Θ n) →₀ k)
        (fun n => descend Λ (d' n)) n :=
  betti_eq_of_homotopyEquiv (isChainMap_descend Λ hd hd' hκe hκ)
    (isChainMap_descend Λ hd' hd hμe hμ) (isChainHomotopy_descend Λ hd hκe hμe hDe hD)
    (isChainHomotopy_descend Λ hd' hμe hκe hD'e hD') n

end Complexes

end

end B0096

module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic.Abel

@[expose] public section

namespace B0096

noncomputable section

open Finsupp

variable (k : Type*) [CommRing k]

section Translation

variable {G X : Type*} [Group G]

def leftTranslation (g : G) : (G × X →₀ k) ≃ₗ[k] (G × X →₀ k) :=
  Finsupp.domLCongr (Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl X))

theorem leftTranslation_single (g h : G) (x : X) (c : k) :
    leftTranslation k g (single (h, x) c) = single (g * h, x) c := by
  simp [leftTranslation]

theorem leftTranslation_mul (g h : G) (v : G × X →₀ k) :
    leftTranslation k (g * h) v = leftTranslation k g (leftTranslation k h v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p c =>
    obtain ⟨a, x⟩ := p
    simp only [leftTranslation_single, mul_assoc]

theorem leftTranslation_one (v : G × X →₀ k) : leftTranslation k (1 : G) v = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p c =>
    obtain ⟨a, x⟩ := p
    simp only [leftTranslation_single, one_mul]

def groupTranslation (g : G) : (G →₀ k) ≃ₗ[k] (G →₀ k) :=
  Finsupp.domLCongr (Equiv.mulLeft g)

theorem groupTranslation_single (g h : G) (c : k) :
    groupTranslation k g (single h c) = single (g * h) c := by
  simp [groupTranslation]

def translationAut : G →* MulAut (Multiplicative (G × X →₀ k)) where
  toFun g := AddEquiv.toMultiplicative (leftTranslation k g).toAddEquiv
  map_one' := by
    refine MulEquiv.ext fun v => ?_
    simp [leftTranslation_one]
  map_mul' g h := by
    refine MulEquiv.ext fun v => ?_
    simp [leftTranslation_mul]

end Translation

variable {W : Type*}

def foxHom :
    FreeGroup W →* Multiplicative (FreeGroup W × W →₀ k) ⋊[translationAut k] FreeGroup W :=
  FreeGroup.lift fun x => ⟨Multiplicative.ofAdd (single (1, x) 1), FreeGroup.of x⟩

theorem foxHom_right (g : FreeGroup W) : (foxHom k g).right = g := by
  have h : (SemidirectProduct.rightHom).comp (foxHom k) = MonoidHom.id (FreeGroup W) :=
    FreeGroup.ext_hom _ _ fun x => by simp [foxHom, SemidirectProduct.rightHom]
  exact DFunLike.congr_fun h g

def foxDerivative (g : FreeGroup W) : FreeGroup W × W →₀ k :=
  Multiplicative.toAdd (foxHom k g).left

theorem foxDerivative_mul (g h : FreeGroup W) :
    foxDerivative k (g * h) = foxDerivative k g + leftTranslation k g (foxDerivative k h) := by
  rw [foxDerivative, map_mul, SemidirectProduct.mul_left, foxHom_right]
  rfl

theorem foxDerivative_one : foxDerivative k (1 : FreeGroup W) = 0 := by
  simp [foxDerivative]

theorem foxDerivative_of (x : W) : foxDerivative k (FreeGroup.of x) = single (1, x) 1 := by
  simp [foxDerivative, foxHom]

theorem foxDerivative_inv (g : FreeGroup W) :
    foxDerivative k g⁻¹ = -leftTranslation k g⁻¹ (foxDerivative k g) := by
  have h := foxDerivative_mul k g⁻¹ g
  rw [inv_mul_cancel, foxDerivative_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def cayleyBoundary : (FreeGroup W × W →₀ k) →ₗ[k] (FreeGroup W →₀ k) :=
  linearCombination k fun p => single (p.1 * FreeGroup.of p.2) 1 - single p.1 1

theorem cayleyBoundary_single (g : FreeGroup W) (x : W) (c : k) :
    cayleyBoundary k (single (g, x) c) = c • (single (g * FreeGroup.of x) 1 - single g 1) := by
  rw [cayleyBoundary, linearCombination_single]

theorem cayleyBoundary_leftTranslation (h : FreeGroup W) (v : FreeGroup W × W →₀ k) :
    cayleyBoundary k (leftTranslation k h v) = groupTranslation k h (cayleyBoundary k v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add v w hv hw => simp only [map_add, hv, hw]
  | single p c =>
    obtain ⟨a, x⟩ := p
    simp only [leftTranslation_single, cayleyBoundary_single, map_smul, map_sub,
      groupTranslation_single, mul_assoc]

theorem cayleyBoundary_foxDerivative (g : FreeGroup W) :
    cayleyBoundary k (foxDerivative k g) = single g 1 - single 1 1 := by
  induction g using FreeGroup.induction_on with
  | one => simp [foxDerivative_one]
  | of x => simp [foxDerivative_of, cayleyBoundary_single]
  | inv_of x ih =>
    rw [foxDerivative_inv, map_neg, cayleyBoundary_leftTranslation, ih, map_sub,
      groupTranslation_single, groupTranslation_single, inv_mul_cancel, mul_one, neg_sub]
  | mul x y hx hy =>
    rw [foxDerivative_mul, map_add, cayleyBoundary_leftTranslation, hx, hy, map_sub,
      groupTranslation_single, groupTranslation_single, mul_one]
    abel

def foxMap : (FreeGroup W →₀ k) →ₗ[k] (FreeGroup W × W →₀ k) :=
  linearCombination k (foxDerivative k)

theorem foxMap_single (g : FreeGroup W) (c : k) :
    foxMap k (single g c) = c • foxDerivative k g :=
  linearCombination_single _ _ _

theorem foxMap_cayleyBoundary (v : FreeGroup W × W →₀ k) :
    foxMap k (cayleyBoundary k v) = v := by
  have h : (foxMap k).comp (cayleyBoundary k (W := W)) = LinearMap.id := by
    refine Finsupp.lhom_ext fun p c => ?_
    obtain ⟨g, x⟩ := p
    simp [cayleyBoundary_single, foxMap_single, foxDerivative_mul, foxDerivative_of,
      leftTranslation_single, smul_single]
  exact DFunLike.congr_fun h v

theorem cayleyBoundary_injective : Function.Injective (cayleyBoundary k (W := W)) :=
  Function.LeftInverse.injective (foxMap_cayleyBoundary k)

theorem eq_sum_of_mapDomain_eq_zero {G Q : Type*} [Group G] (π : G → Q) (s : Q → G)
    (y : G →₀ k) (hy : mapDomain π y = 0) :
    y = y.sum fun g c => c • (single g 1 - single (s (π g)) 1) := by
  have h : (y.sum fun g c => c • (single g (1 : k) - single (s (π g)) 1)) =
      y - mapDomain (s ∘ π) y := by
    simp only [smul_sub, smul_single, smul_eq_mul, mul_one, Finsupp.sum_sub, Finsupp.sum_single,
      mapDomain, Function.comp_apply]
  rw [h, mapDomain_comp, hy, mapDomain_zero, sub_zero]

theorem single_sub_single_eq (g h : FreeGroup W) :
    (single g 1 - single h 1 : FreeGroup W →₀ k) =
      cayleyBoundary k (leftTranslation k h (foxDerivative k (h⁻¹ * g))) := by
  rw [cayleyBoundary_leftTranslation, cayleyBoundary_foxDerivative, map_sub,
    groupTranslation_single, groupTranslation_single, mul_inv_cancel_left, mul_one]

end

end B0096

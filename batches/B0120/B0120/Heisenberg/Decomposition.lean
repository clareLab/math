module

public import B0120.Heisenberg.Fourier
public import B0120.Statements.Main
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

namespace B0120

open Module Matrix

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}

def centralPart (c : Fin b → F) (t : F) : Matrix (Fin b) (Fin b) K :=
  Matrix.diagonal fun i => if t = c i then 1 else 0

def characterSum (ψ : AddChar F K) (A : F → Matrix (Fin b) (Fin b) K) (u : F) :
    Matrix (Fin b) (Fin b) K :=
  ∑ x, ψ (u * x) • A x

def centralCharacter (ψ : AddChar F K) (c : Fin b → F) (l : F) : Matrix (Fin b) (Fin b) K :=
  Matrix.diagonal fun i => ψ (l * c i)

def convolutionOperator (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K) :
    (F × F × F → Fin b → K) →ₗ[K] (F × F × F → Fin b → K) :=
  LinearMap.pi fun h =>
    ∑ t, (centralPart c t).mulVecLin ∘ₗ LinearMap.proj (h.1, h.2.1, h.2.2 + t) +
    ∑ x, (A x).mulVecLin ∘ₗ LinearMap.proj (h.1 + x, h.2.1, h.2.2 + h.2.1 * x) +
    ∑ y, (B y).mulVecLin ∘ₗ LinearMap.proj (h.1, h.2.1 + y, h.2.2)

theorem convolutionOperator_apply (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (φ : F × F × F → Fin b → K) (h : F × F × F) :
    convolutionOperator c A B φ h =
      ∑ t, centralPart c t *ᵥ φ (h.1, h.2.1, h.2.2 + t) +
      ∑ x, A x *ᵥ φ (h.1 + x, h.2.1, h.2.2 + h.2.1 * x) +
      ∑ y, B y *ᵥ φ (h.1, h.2.1 + y, h.2.2) := by
  simp [convolutionOperator]

omit [Fintype F] [DecidableEq F] in
theorem heisenbergMul_inv_mul (h g : F × F × F) :
    heisenbergMul (heisenbergInv h) (heisenbergMul h g) = g := by
  obtain ⟨r, s, t⟩ := h
  obtain ⟨x, y, z⟩ := g
  simp only [heisenbergMul, heisenbergInv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

omit [Fintype F] [DecidableEq F] in
theorem heisenbergMul_mul_inv (h g : F × F × F) :
    heisenbergMul h (heisenbergMul (heisenbergInv h) g) = g := by
  obtain ⟨r, s, t⟩ := h
  obtain ⟨x, y, z⟩ := g
  simp only [heisenbergMul, heisenbergInv, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

def heisenbergLeftMul (h : F × F × F) : (F × F × F) ≃ (F × F × F) where
  toFun g := heisenbergMul h g
  invFun g := heisenbergMul (heisenbergInv h) g
  left_inv g := heisenbergMul_inv_mul h g
  right_inv g := heisenbergMul_mul_inv h g

theorem ite_mulVec_zero (p : Prop) [Decidable p] (M : Matrix (Fin b) (Fin b) K) (v : Fin b → K) :
    (if p then M else 0) *ᵥ v = if p then M *ᵥ v else 0 := by
  split_ifs <;> simp

theorem sum_ite_third {W : Type*} [AddCommMonoid W] (G : F × F × F → W) :
    ∑ g, (if g.1 = 0 ∧ g.2.1 = 0 then G g else 0) = ∑ t, G (0, 0, t) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : F) (fun r _ hr => by simp [hr]) (by simp),
    Finset.sum_eq_single (0 : F) (fun s _ hs => by simp [hs]) (by simp)]
  simp

theorem sum_ite_first {W : Type*} [AddCommMonoid W] (G : F × F × F → W) :
    ∑ g, (if g.2.1 = 0 ∧ g.2.2 = 0 then G g else 0) = ∑ x, G (x, 0, 0) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (0 : F) (fun s _ hs => by simp [hs]) (by simp),
    Finset.sum_eq_single (0 : F) (fun t _ ht => by simp [ht]) (by simp)]
  simp

theorem sum_ite_second {W : Type*} [AddCommMonoid W] (G : F × F × F → W) :
    ∑ g, (if g.1 = 0 ∧ g.2.2 = 0 then G g else 0) = ∑ y, G (0, y, 0) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : F) (fun r _ hr => by simp [hr]) (by simp)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (0 : F) (fun t _ ht => by simp [ht]) (by simp)]
  simp

theorem sum_heisenbergSum_mulVec (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (Φ : F × F × F → Fin b → K) :
    ∑ g, heisenbergSum c A B g *ᵥ Φ g =
      ∑ t, centralPart c t *ᵥ Φ (0, 0, t) + ∑ x, A x *ᵥ Φ (x, 0, 0) +
        ∑ y, B y *ᵥ Φ (0, y, 0) := by
  simp only [heisenbergSum, Matrix.add_mulVec, Finset.sum_add_distrib, ite_mulVec_zero]
  rw [sum_ite_third, sum_ite_first, sum_ite_second]
  rfl

theorem convolutionOperator_apply_eq_sum (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K)
    (φ : F × F × F → Fin b → K) (h : F × F × F) :
    convolutionOperator c A B φ h = ∑ g, heisenbergSum c A B g *ᵥ φ (heisenbergMul h g) := by
  rw [sum_heisenbergSum_mulVec, convolutionOperator_apply]
  simp [heisenbergMul]

theorem rank_convolutionMatrix (c : Fin b → F) (A B : F → Matrix (Fin b) (Fin b) K) :
    (convolutionMatrix (heisenbergSum c A B)).rank =
      finrank K ↥(LinearMap.range (convolutionOperator c A B)) := by
  set e := LinearEquiv.curry K K (F × F × F) (Fin b)
  have h : convolutionOperator c A B =
      (e : ((F × F × F) × Fin b → K) →ₗ[K] (F × F × F → Fin b → K)) ∘ₗ
        (convolutionMatrix (heisenbergSum c A B)).mulVecLin ∘ₗ
        (e.symm : (F × F × F → Fin b → K) →ₗ[K] ((F × F × F) × Fin b → K)) := by
    refine LinearMap.ext fun φ => funext fun h => funext fun i => ?_
    have lhs : (∑ g, heisenbergSum c A B g *ᵥ φ (heisenbergMul h g)) i =
        ∑ g, ∑ j, heisenbergSum c A B g i j * φ (heisenbergMul h g) j := by
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
    have rhs : ((e : ((F × F × F) × Fin b → K) →ₗ[K] (F × F × F → Fin b → K)) ∘ₗ
        (convolutionMatrix (heisenbergSum c A B)).mulVecLin ∘ₗ
        (e.symm : (F × F × F → Fin b → K) →ₗ[K] ((F × F × F) × Fin b → K))) φ h i =
        ∑ h', ∑ j, heisenbergSum c A B (heisenbergMul (heisenbergInv h) h') i j * φ h' j := by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.coe_curry,
        LinearEquiv.coe_curry_symm, Matrix.mulVecLin_apply, Function.curry_apply,
        Matrix.mulVec, dotProduct, convolutionMatrix]
      rw [Fintype.sum_prod_type]
      rfl
    rw [convolutionOperator_apply_eq_sum, lhs, rhs]
    conv_rhs => rw [← Equiv.sum_comp (heisenbergLeftMul h)]
    simp only [heisenbergLeftMul, Equiv.coe_fn_mk, heisenbergMul_inv_mul]
  rw [h, finrank_range_equiv_comp]
  rfl

end B0120

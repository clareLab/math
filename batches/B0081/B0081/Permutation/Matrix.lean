module

public import B0081.Permutation.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

namespace B0081

open Matrix

open scoped Kronecker

variable {R : Type*} [CommRing R] (G : Type*) [Group G]

section Equivariant

variable {X Y Z : Type*} [MulAction G X] [MulAction G Y] [MulAction G Z]

def IsEquivariantMatrix (M : Matrix Y X R) : Prop :=
  ∀ (g : G) (y : Y) (x : X), M (g • y) (g • x) = M y x

variable {G}

omit [CommRing R] in
theorem IsEquivariantMatrix.submatrix_smul {M : Matrix Y X R} (hM : IsEquivariantMatrix G M)
    (g : G) : M.submatrix (g • ·) (g • ·) = M :=
  Matrix.ext fun y x ↦ hM g y x

theorem isEquivariantMatrix_one [DecidableEq X] :
    IsEquivariantMatrix G (1 : Matrix X X R) := by
  intro g x x'
  simp only [Matrix.one_apply, smul_left_cancel_iff]

theorem IsEquivariantMatrix.smul {M : Matrix Y X R} (hM : IsEquivariantMatrix G M) (r : R) :
    IsEquivariantMatrix G (r • M) := by
  intro g y x
  simp only [Matrix.smul_apply, hM g]

theorem IsEquivariantMatrix.kronecker {X₁ X₂ Y₁ Y₂ : Type*} [MulAction G X₁] [MulAction G X₂]
    [MulAction G Y₁] [MulAction G Y₂] {M : Matrix Y₁ X₁ R} {N : Matrix Y₂ X₂ R}
    (hM : IsEquivariantMatrix G M) (hN : IsEquivariantMatrix G N) :
    IsEquivariantMatrix G (M ⊗ₖ N) := by
  rintro g ⟨y₁, y₂⟩ ⟨x₁, x₂⟩
  simp only [Prod.smul_mk, kronecker_apply, hM g, hN g]

omit [CommRing R] in
theorem IsEquivariantMatrix.fromBlocks {X₁ X₂ Y₁ Y₂ : Type*} [MulAction G X₁]
    [MulAction G X₂] [MulAction G Y₁] [MulAction G Y₂] {A : Matrix Y₁ X₁ R}
    {B : Matrix Y₁ X₂ R} {C : Matrix Y₂ X₁ R} {D : Matrix Y₂ X₂ R}
    (hA : IsEquivariantMatrix G A) (hB : IsEquivariantMatrix G B)
    (hC : IsEquivariantMatrix G C) (hD : IsEquivariantMatrix G D) :
    IsEquivariantMatrix G (Matrix.fromBlocks A B C D) := by
  rintro g (y | y) (x | x)
  · exact hA g y x
  · exact hB g y x
  · exact hC g y x
  · exact hD g y x

end Equivariant

section Isomorphism

variable {G}

variable {X Y : Type*} [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y]

def matrixLinearEquiv (M : Matrix Y X R) (N : Matrix X Y R) (h₁ : M * N = 1) (h₂ : N * M = 1) :
    (X →₀ R) ≃ₗ[R] (Y →₀ R) :=
  (Finsupp.linearEquivFunOnFinite R R X).trans (LinearEquiv.trans
    { toFun := fun v ↦ M *ᵥ v
      invFun := fun w ↦ N *ᵥ w
      map_add' := Matrix.mulVec_add M
      map_smul' := fun r v ↦ Matrix.mulVec_smul M r v
      left_inv := fun v ↦ by simp only [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]
      right_inv := fun w ↦ by simp only [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec] }
    (Finsupp.linearEquivFunOnFinite R R Y).symm)

theorem matrixLinearEquiv_single_apply (M : Matrix Y X R) (N : Matrix X Y R) (h₁ : M * N = 1)
    (h₂ : N * M = 1) (x : X) (r : R) (y : Y) :
    matrixLinearEquiv M N h₁ h₂ (Finsupp.single x r) y = M y x * r := by
  simp [matrixLinearEquiv, Matrix.mulVec_single]
  ring

theorem isomorphicPermutationModules_of_matrix (M : Matrix Y X R) (N : Matrix X Y R)
    (hM : IsEquivariantMatrix G M) (h₁ : M * N = 1) (h₂ : N * M = 1) :
    IsomorphicPermutationModules R G X Y := by
  refine isomorphicPermutationModules_iff.mpr ⟨matrixLinearEquiv M N h₁ h₂, fun g ↦
    Finsupp.lhom_ext fun x r ↦ Finsupp.ext fun y ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, matrixLinearEquiv_single_apply]
  obtain ⟨y', rfl⟩ : ∃ y', g • y' = y := ⟨g⁻¹ • y, smul_inv_smul g y⟩
  rw [Finsupp.mapDomain_apply_of_injective (MulAction.injective g),
    matrixLinearEquiv_single_apply, hM g]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem IsEquivariantFinsupp.single_apply {F : (X →₀ R) →ₗ[R] (Y →₀ R)}
    (hF : IsEquivariantFinsupp R G X Y F) (g : G) (y : Y) (x : X) :
    F (Finsupp.single (g • x) 1) (g • y) = F (Finsupp.single x 1) y := by
  have := LinearMap.congr_fun (hF g) (Finsupp.single x 1)
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at this
  rw [this, Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]

theorem exists_matrix_of_isomorphicPermutationModules (h : IsomorphicPermutationModules R G X Y) :
    ∃ (M : Matrix Y X R) (N : Matrix X Y R), IsEquivariantMatrix G M ∧
      IsEquivariantMatrix G N ∧ M * N = 1 ∧ N * M = 1 := by
  obtain ⟨E, hE⟩ := isomorphicPermutationModules_iff.mp h
  let E' : (X → R) ≃ₗ[R] (Y → R) := (Finsupp.linearEquivFunOnFinite R R X).symm.trans
    (E.trans (Finsupp.linearEquivFunOnFinite R R Y))
  have hE' : ∀ x, E' (Pi.single x 1) = ⇑(E (Finsupp.single x 1)) := fun x ↦ by
    simp only [E', LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_symm_single]
    rfl
  have hE's : ∀ y, E'.symm (Pi.single y 1) = ⇑(E.symm (Finsupp.single y 1)) := fun y ↦ by
    simp only [E', LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
      Finsupp.linearEquivFunOnFinite_symm_single]
    rfl
  refine ⟨LinearMap.toMatrix' E'.toLinearMap, LinearMap.toMatrix' E'.symm.toLinearMap,
    fun g y x ↦ ?_, fun g x y ↦ ?_, ?_, ?_⟩
  · simp only [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, hE']
    exact IsEquivariantFinsupp.single_apply hE g y x
  · simp only [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, hE's]
    exact IsEquivariantFinsupp.single_apply (isEquivariantFinsupp_symm hE) g x y
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]

end Isomorphism

section Adjugate

variable {G} [IsDomain R]

variable {X Y : Type*} [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y] [DecidableEq X]
  [DecidableEq Y]

theorem exists_equivariant_mul_eq_smul_one {f : Matrix Y X R} (hf : IsEquivariantMatrix G f)
    (e : X ≃ Y) (ha : (f.submatrix id e.symm).det ≠ 0) :
    ∃ f' : Matrix X Y R, IsEquivariantMatrix G f' ∧
      f' * f = (f.submatrix id e.symm).det • 1 ∧ f * f' = (f.submatrix id e.symm).det • 1 := by
  set F := f.submatrix id e.symm with hF
  have hfF : f = F.submatrix id e := by
    ext y x
    simp [hF]
  set f' := (adjugate F).submatrix e id with hf'
  have h₁ : f' * f = F.det • 1 := by
    rw [hfF]
    refine (Matrix.submatrix_mul_equiv (adjugate F) F e (Equiv.refl Y) e).trans ?_
    rw [adjugate_mul]
    ext i j
    simp [Matrix.one_apply]
  have h₂ : f * f' = F.det • 1 := by
    rw [hfF]
    refine (Matrix.submatrix_mul_equiv F (adjugate F) (Equiv.refl Y) e (Equiv.refl Y)).trans ?_
    rw [mul_adjugate]
    ext i j
    simp [Matrix.one_apply]
  refine ⟨f', fun g x y ↦ ?_, h₁, h₂⟩
  have hσ : f'.submatrix (g • ·) (g • ·) * f = F.det • 1 := by
    conv_lhs => rw [← hf.submatrix_smul g]
    refine (Matrix.submatrix_mul_equiv f' f (g • ·) (MulAction.toPerm g) (g • ·)).trans ?_
    rw [h₁]
    ext i j
    simp [Matrix.one_apply]
  have h0 : F.det • (f'.submatrix (g • ·) (g • ·) - f') = 0 := by
    calc F.det • (f'.submatrix (g • ·) (g • ·) - f')
        = (f'.submatrix (g • ·) (g • ·) - f') * (f * f') := by
          rw [h₂, Matrix.mul_smul, Matrix.mul_one]
      _ = (f'.submatrix (g • ·) (g • ·) * f - f' * f) * f' := by
          simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hσ, h₁, sub_self, Matrix.zero_mul]
  have := congrFun (congrFun h0 x) y
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, Matrix.submatrix_apply,
    smul_eq_mul, mul_eq_zero, ha, false_or, sub_eq_zero] at this
  exact this

end Adjugate

section Bezout

variable {G}

variable {S₁ T₁ S₂ T₂ : Type*} [MulAction G S₁] [MulAction G T₁] [MulAction G S₂]
  [MulAction G T₂] [Fintype S₁] [Fintype T₁] [Fintype S₂] [Fintype T₂] [DecidableEq S₁]
  [DecidableEq T₁] [DecidableEq S₂] [DecidableEq T₂]

theorem isomorphicPermutationModules_of_bezout {f : Matrix T₁ S₁ R} {f' : Matrix S₁ T₁ R}
    {g : Matrix T₂ S₂ R} {g' : Matrix S₂ T₂ R} {a b c d : R} (hf : IsEquivariantMatrix G f)
    (hf' : IsEquivariantMatrix G f') (hg : IsEquivariantMatrix G g)
    (hg' : IsEquivariantMatrix G g') (h₁ : f' * f = a • 1) (h₂ : f * f' = a • 1)
    (h₃ : g' * g = b • 1) (h₄ : g * g' = b • 1) (h : c * a + d * b = 1) :
    IsomorphicPermutationModules R G (S₁ × S₂ ⊕ T₁ × T₂) (S₁ × T₂ ⊕ T₁ × S₂) := by
  refine isomorphicPermutationModules_of_matrix
    (Matrix.fromBlocks ((1 : Matrix S₁ S₁ R) ⊗ₖ g) (c • (f' ⊗ₖ (1 : Matrix T₂ T₂ R)))
      (f ⊗ₖ (1 : Matrix S₂ S₂ R)) (-d • ((1 : Matrix T₁ T₁ R) ⊗ₖ g')))
    (Matrix.fromBlocks (d • ((1 : Matrix S₁ S₁ R) ⊗ₖ g')) (c • (f' ⊗ₖ (1 : Matrix S₂ S₂ R)))
      (f ⊗ₖ (1 : Matrix T₂ T₂ R)) (-((1 : Matrix T₁ T₁ R) ⊗ₖ g)))
    ((isEquivariantMatrix_one.kronecker hg).fromBlocks
      ((hf'.kronecker isEquivariantMatrix_one).smul c)
      (hf.kronecker isEquivariantMatrix_one)
      ((isEquivariantMatrix_one.kronecker hg').smul (-d))) ?_ ?_
  all_goals
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_neg, Matrix.neg_mul,
      ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, h₁, h₂, h₃, h₄, smul_kronecker,
      kronecker_smul, smul_smul, one_kronecker_one, neg_smul, neg_neg]
    congr 1 <;> first
      | module
      | (conv_rhs => rw [← one_smul R (1 : Matrix _ _ R), ← h]); module

end Bezout

end B0081

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0120

open Module

section Ranks

variable {K V V' W W' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem finrank_range_equiv_comp (e₁ : V' ≃ₗ[K] V) (T : V →ₗ[K] W) (e₂ : W ≃ₗ[K] W') :
    finrank K ↥(LinearMap.range ((e₂ : W →ₗ[K] W') ∘ₗ T ∘ₗ (e₁ : V' →ₗ[K] V))) =
      finrank K ↥(LinearMap.range T) := by
  rw [LinearMap.range_comp, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    LinearEquiv.finrank_map_eq]

theorem finrank_range_add_le [FiniteDimensional K W] (f g : V →ₗ[K] W) :
    finrank K ↥(LinearMap.range (f + g)) ≤
      finrank K ↥(LinearMap.range f) + finrank K ↥(LinearMap.range g) := by
  have h1 : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have h3 := Submodule.finrank_mono h1
  omega

theorem finrank_range_neg (f : V →ₗ[K] W) :
    finrank K ↥(LinearMap.range (-f)) = finrank K ↥(LinearMap.range f) := by
  rw [LinearMap.range_neg]

theorem finrank_range_sub_le [FiniteDimensional K W] (f g : V →ₗ[K] W) :
    finrank K ↥(LinearMap.range (f - g)) ≤
      finrank K ↥(LinearMap.range f) + finrank K ↥(LinearMap.range g) := by
  rw [sub_eq_add_neg, ← finrank_range_neg g]
  exact finrank_range_add_le f (-g)

end Ranks

section Pointwise

variable {K α : Type*} [Field K] [Fintype α] {V W : α → Type*} [∀ a, AddCommGroup (V a)]
  [∀ a, Module K (V a)] [∀ a, AddCommGroup (W a)] [∀ a, Module K (W a)]
  [∀ a, FiniteDimensional K (W a)]

omit [Fintype α] [∀ (a : α), FiniteDimensional K (W a)] in
theorem range_piMap (T : (a : α) → V a →ₗ[K] W a) :
    LinearMap.range (LinearMap.piMap T) = Submodule.pi Set.univ fun a => LinearMap.range (T a) := by
  ext w
  simp only [LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨v, rfl⟩ a
    exact ⟨v a, rfl⟩
  · intro h
    choose v hv using h
    exact ⟨v, funext hv⟩

noncomputable def piSubmoduleEquiv (p : (a : α) → Submodule K (W a)) :
    ↥(Submodule.pi Set.univ p) ≃ₗ[K] ((a : α) → ↥(p a)) where
  toFun v a := ⟨(v : (a : α) → W a) a, v.2 a (Set.mem_univ a)⟩
  invFun w := ⟨fun a => (w a : W a), fun a _ => (w a).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem finrank_range_piMap (T : (a : α) → V a →ₗ[K] W a) :
    finrank K ↥(LinearMap.range (LinearMap.piMap T)) = ∑ a, finrank K ↥(LinearMap.range (T a)) := by
  rw [range_piMap, LinearEquiv.finrank_eq (piSubmoduleEquiv _), Module.finrank_pi_fintype]

end Pointwise

section MatrixAction

variable {K I J L W : Type*} [Field K] [Fintype I] [Fintype J] [AddCommGroup W] [Module K W]

def matrixAction (P : Matrix J I K) : (I → W) →ₗ[K] (J → W) where
  toFun η j := ∑ i, P j i • η i
  map_add' η η' := by
    funext j
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c η := by
    funext j
    simp [Finset.smul_sum, smul_comm c]

omit [Fintype J] in
theorem matrixAction_apply (P : Matrix J I K) (η : I → W) (j : J) :
    matrixAction P η j = ∑ i, P j i • η i := rfl

theorem matrixAction_mul [Fintype L] (P : Matrix L J K) (Q : Matrix J I K) :
    (matrixAction (W := W) P) ∘ₗ (matrixAction Q) = matrixAction (P * Q) := by
  refine LinearMap.ext fun η => funext fun l => ?_
  simp only [LinearMap.comp_apply, matrixAction_apply, Matrix.mul_apply, Finset.smul_sum,
    smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem matrixAction_one [DecidableEq I] :
    matrixAction (W := W) (1 : Matrix I I K) = LinearMap.id := by
  refine LinearMap.ext fun η => funext fun i => ?_
  simp [matrixAction_apply, Matrix.one_apply]

noncomputable def matrixActionEquiv [DecidableEq I] [DecidableEq J] (P : Matrix J I K)
    (Q : Matrix I J K) (hPQ : P * Q = 1) (hQP : Q * P = 1) : (I → W) ≃ₗ[K] (J → W) :=
  LinearEquiv.ofLinearMap (matrixAction P) (matrixAction Q)
    (by rw [matrixAction_mul, hPQ, matrixAction_one])
    (by rw [matrixAction_mul, hQP, matrixAction_one])

theorem matrixActionEquiv_apply [DecidableEq I] [DecidableEq J] (P : Matrix J I K)
    (Q : Matrix I J K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (η : I → W) :
    matrixActionEquiv P Q hPQ hQP η = matrixAction P η := rfl

theorem matrixActionEquiv_symm_apply [DecidableEq I] [DecidableEq J] (P : Matrix J I K)
    (Q : Matrix I J K) (hPQ : P * Q = 1) (hQP : Q * P = 1) (ξ : J → W) :
    (matrixActionEquiv P Q hPQ hQP).symm ξ = matrixAction Q ξ := rfl

end MatrixAction

end B0120

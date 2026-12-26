module

public import B0136.Free
public import B0136.Isomorphism
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace B0136

open Polynomial Matrix

theorem eq_zero_of_sum_mul_pow_eq_zero {K : Type*} [Field K] (a : Plane → K)
    (ha : Function.Injective a) (c : Fin 4 → K)
    (h : ∀ q, ∑ k : Fin 4, c k * a q ^ (k : ℕ) = 0) : c = 0 := by
  have hdeg : (∑ k : Fin 4, C (c k) * X ^ (k : ℕ)).natDegree < Fintype.card Plane := by
    have h3 : (∑ k : Fin 4, C (c k) * X ^ (k : ℕ)).natDegree ≤ 3 :=
      natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (natDegree_C_mul_X_pow_le _ _).trans (by have := k.isLt; omega)
    have hc : Fintype.card Plane = 4 := by simp [Fintype.card_prod]
    omega
  have hP : ∑ k : Fin 4, C (c k) * X ^ (k : ℕ) = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ ha (fun q => by simp [eval_finsetSum, h q])
      hdeg
  funext k
  have := congrArg (fun Q : K[X] => Q.coeff k) hP
  simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this

theorem exists_hyperplaneMatricesInvertible {n : ℕ} (hn : 3 ≤ n) :
    ∃ A : Matrix (Plane × Fin n) (Plane × Fin n) (ZMod 2), HyperplaneMatricesInvertible A := by
  have hn0 : n ≠ 0 := by omega
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 n hn0
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 n) = n := GaloisField.finrank 2 hn0
  have h8 : Fintype.card Space ≤ Fintype.card (GaloisField 2 n) := by
    rw [hcard]
    have : Fintype.card Space = 2 ^ 3 := by simp [Fintype.card_prod]
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le h8
  let e : (Fin n → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 n :=
    LinearEquiv.ofFinrankEq _ _ (by simp [hfr])
  let ev : (Fin 4 → GaloisField 2 n) →ₗ[ZMod 2] (Space × Fin n → ZMod 2) :=
    { toFun := fun c k => e.symm (∑ j : Fin 4, c j * a k.1 ^ (j : ℕ)) k.2
      map_add' := fun c d => by
        funext k
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r c => by
        funext k
        simp only [Pi.smul_apply, smul_mul_assoc, ← Finset.smul_sum, map_smul,
          RingHom.id_apply] }
  have hinj : ∀ p : Plane → Space, Function.Injective p →
      Function.Injective
        ((LinearMap.funLeft (ZMod 2) (ZMod 2) (fun k : Plane × Fin n => (p k.1, k.2))) ∘ₗ ev) := by
    intro p hp
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    apply eq_zero_of_sum_mul_pow_eq_zero (fun q => a (p q)) (a.injective.comp hp) c
    intro q
    apply e.symm.injective
    rw [map_zero]
    funext i
    exact congrFun hc (q, i)
  have hfin : Module.finrank (ZMod 2) (Fin 4 → GaloisField 2 n) =
      Module.finrank (ZMod 2) (Plane × Fin n → ZMod 2) := by
    rw [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
    simp [hfr, Fintype.card_prod]
  have hp₀ : Function.Injective (fun q : Plane => ((0, q) : Space)) := fun q q' h => by
    simpa using h
  let α : (Fin 4 → GaloisField 2 n) ≃ₗ[ZMod 2] (Plane × Fin n → ZMod 2) :=
    LinearEquiv.ofBijective _ ⟨hinj _ hp₀,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 (hinj _ hp₀)⟩
  let β := (LinearMap.funLeft (ZMod 2) (ZMod 2)
    (fun k : Plane × Fin n => (((1, k.1) : Space), k.2))) ∘ₗ ev
  refine ⟨LinearMap.toMatrix' (β ∘ₗ α.symm.toLinearMap), ?_⟩
  have hgraph : ∀ x, graphMatrix (LinearMap.toMatrix' (β ∘ₗ α.symm.toLinearMap)) *ᵥ x =
      ev (α.symm x) := by
    intro x
    funext k
    obtain ⟨⟨c, q⟩, i⟩ := k
    rcases zmod_two_cases c with rfl | rfl
    · rw [graphMatrix_mulVec_zero]
      exact (congrFun (α.apply_symm_apply x) (q, i)).symm
    · rw [graphMatrix_mulVec_one, LinearMap.toMatrix'_mulVec]
      rfl
  intro t ht ε
  have hp : Function.Injective (fun q : Plane => coordinateMap t (ε, q)) := fun q q' h => by
    have := (coordinateMap_bijective t).1 h
    simpa using this
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hfun : (hyperplaneMatrix t ε (LinearMap.toMatrix' (β ∘ₗ α.symm.toLinearMap))).mulVec =
      fun x => ((LinearMap.funLeft (ZMod 2) (ZMod 2)
        (fun k : Plane × Fin n => (coordinateMap t (ε, k.1), k.2))) ∘ₗ ev) (α.symm x) := by
    funext x
    rw [LinearMap.comp_apply, ← hgraph]
    rfl
  rw [hfun]
  exact (hinj _ hp).comp α.symm.injective

end B0136

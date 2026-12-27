module

public import B0105.Multilinear.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace B0105

open Finset Function
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {H : Type*} [AddCommGroup H]
  [Module K H]

def matrixMap {n u : ℕ} (b : Module.Basis (Fin n) K H) (M : Fin u → Fin n → K) :
    H →ₗ[K] (Fin u → K) where
  toFun w i := ∑ k, M i k * b.repr w k
  map_add' w w' := by
    funext i
    simp only [map_add, Finsupp.add_apply, mul_add, sum_add_distrib, Pi.add_apply]
  map_smul' a w := by
    funext i
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Pi.smul_apply,
      mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem card_matrixMap_eq_zero {n u : ℕ} (b : Module.Basis (Fin n) K H) {w : H} (hw : w ≠ 0) :
    #{M : Fin u → Fin n → K | matrixMap b M w = 0} * Fintype.card K ^ u =
      Fintype.card (Fin u → Fin n → K) := by
  obtain ⟨k₀, hk₀⟩ : ∃ k, b.repr w k ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (b.repr.injective (by ext k; simp [h k]))
  let ev : (Fin u → Fin n → K) →+ (Fin u → K) :=
    { toFun := fun M => matrixMap b M w
      map_zero' := by
        funext i
        simp [matrixMap]
      map_add' := fun M M' => by
        funext i
        simp only [matrixMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, add_mul,
          sum_add_distrib] }
  have hsurj : Surjective ev := fun y => by
    refine ⟨fun i k => if k = k₀ then y i / b.repr w k₀ else 0, ?_⟩
    funext i
    simp only [ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, matrixMap, LinearMap.coe_mk,
      AddHom.coe_mk, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    exact div_mul_cancel₀ _ hk₀
  have h1 := AddSubgroup.card_ker_mul_card_range ev
  rw [ev.range_eq_top_of_surjective hsurj, AddSubgroup.card_top] at h1
  have h2 : Nat.card ev.ker = #{M : Fin u → Fin n → K | matrixMap b M w = 0} := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun M => by
      simp [ev, AddMonoidHom.mem_ker])
  have h3 : Nat.card (Fin u → K) = Fintype.card K ^ u := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rw [← h2, ← h3, h1, Nat.card_eq_fintype_card]

theorem exists_matrixMap_card_le {n u : ℕ} (b : Module.Basis (Fin n) K H) {A : Type*}
    [Fintype A] (w : A → H) :
    ∃ M : Fin u → Fin n → K,
      #{a | w a ≠ 0 ∧ matrixMap b M (w a) = 0} * Fintype.card K ^ u ≤ Fintype.card A := by
  have key : ∑ M : Fin u → Fin n → K, #{a | w a ≠ 0 ∧ matrixMap b M (w a) = 0} *
      Fintype.card K ^ u ≤ Fintype.card A * Fintype.card (Fin u → Fin n → K) := by
    rw [← sum_mul]
    simp only [card_filter]
    rw [sum_comm, sum_mul]
    calc ∑ a : A, (∑ M : Fin u → Fin n → K,
          if w a ≠ 0 ∧ matrixMap b M (w a) = 0 then 1 else 0) * Fintype.card K ^ u ≤
          ∑ _a : A, Fintype.card (Fin u → Fin n → K) := sum_le_sum fun a _ => by
            by_cases ha : w a = 0
            · simp [ha]
            · have h := card_matrixMap_eq_zero (u := u) b ha
              rw [card_filter] at h
              simp only [ne_eq, ha, not_false_eq_true, true_and]
              exact h.le
      _ = Fintype.card A * Fintype.card (Fin u → Fin n → K) := by
          rw [sum_const, card_univ, smul_eq_mul]
  by_contra hc
  push Not at hc
  refine absurd key (not_le.2 ?_)
  calc Fintype.card A * Fintype.card (Fin u → Fin n → K) =
        ∑ _M : Fin u → Fin n → K, Fintype.card A := by
        rw [sum_const, card_univ, smul_eq_mul, mul_comm]
    _ < _ := sum_lt_sum_of_nonempty univ_nonempty fun M _ => hc M

end B0105

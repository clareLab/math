module

public import B0105.Multilinear.Approximation
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace B0105

open Finset Function
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] {H : Type*} [AddCommGroup H] [Module K H]

theorem exists_outer_approximation [FiniteDimensional K H] {X : Type*} [Fintype X] {r : ℕ}
    (B : Fin r → X → H) (e : ℕ) :
    ∃ h : H →ₗ[K] (Fin (r + e) → K), ∀ μ : Fin r → K,
      #{x | ∑ i, μ i • B i x ≠ 0 ∧ h (∑ i, μ i • B i x) = 0} * Fintype.card K ^ e ≤
        Fintype.card X := by
  set b := Module.finBasis K H
  obtain ⟨M, hM⟩ := exists_matrixMap_card_le b (u := r + e)
    (fun p : (Fin r → K) × X => ∑ i, p.1 i • B i p.2)
  refine ⟨matrixMap b M, fun μ => ?_⟩
  have h1 : #{x | ∑ i, μ i • B i x ≠ 0 ∧ matrixMap b M (∑ i, μ i • B i x) = 0} ≤
      #{p : (Fin r → K) × X | ∑ i, p.1 i • B i p.2 ≠ 0 ∧
        matrixMap b M (∑ i, p.1 i • B i p.2) = 0} := by
    refine card_le_card_of_injOn (fun x => (μ, x)) (fun x hx => ?_) fun x _ y _ h => ?_
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hx ⊢
      exact hx
    · exact congrArg Prod.snd h
  have h2 : Fintype.card ((Fin r → K) × X) = Fintype.card K ^ r * Fintype.card X := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [h2, pow_add] at hM
  have hq : 0 < Fintype.card K ^ r := pow_pos Fintype.card_pos r
  refine Nat.le_of_mul_le_mul_left ?_ hq
  calc Fintype.card K ^ r * (#{x | ∑ i, μ i • B i x ≠ 0 ∧
        matrixMap b M (∑ i, μ i • B i x) = 0} * Fintype.card K ^ e) =
        #{x | ∑ i, μ i • B i x ≠ 0 ∧ matrixMap b M (∑ i, μ i • B i x) = 0} *
          (Fintype.card K ^ r * Fintype.card K ^ e) := by ring
    _ ≤ #{p : (Fin r → K) × X | ∑ i, p.1 i • B i p.2 ≠ 0 ∧
          matrixMap b M (∑ i, p.1 i • B i p.2) = 0} * (Fintype.card K ^ r * Fintype.card K ^ e) :=
        Nat.mul_le_mul_right _ h1
    _ ≤ Fintype.card K ^ r * Fintype.card X := hM

end B0105

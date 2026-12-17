module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace B0014.RankBudget

open Module LinearMap Finset

variable {K V W Y I : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Y] [Module K Y]
  [FiniteDimensional K V] [Fintype I]

theorem rank_budget (R : V →ₗ[K] W) (E : I → V →ₗ[K] Y)
    (h : ∀ f, (∀ i, E i f = 0) → R f = 0) :
    finrank K (range R) ≤ ∑ i, finrank K (range (E i)) := by
  let L : V →ₗ[K] ((i : I) → range (E i)) :=
    LinearMap.pi (fun i => (E i).rangeRestrict)
  have incl : ker L ≤ ker R := by
    intro f hf
    apply mem_ker.mpr
    apply h
    intro i
    have e := congrFun (mem_ker.mp hf) i
    exact congrArg Subtype.val e
  have d := Submodule.finrank_mono incl
  have lo : finrank K (range R) ≤ finrank K (range L) := by
    have u := finrank_range_add_finrank_ker R
    have v := finrank_range_add_finrank_ker L
    omega
  apply lo.trans
  have u := (range L).finrank_le
  rw [Module.finrank_pi_fintype] at u
  exact u

theorem exponent (R : V →ₗ[K] W) (E : I → V →ₗ[K] Y)
    (h : ∀ f, (∀ i, E i f = 0) → R f = 0)
    (binom cost gain : ℝ) (bp : 0 < binom)
    (normal : binom * Real.exp (-cost) ≤ finrank K (range R))
    (each : ∀ i, (finrank K (range (E i)) : ℝ) ≤
      2 * binom * Real.exp (-gain)) :
    Real.exp (gain - cost) ≤ 2 * Fintype.card I := by
  have budget : (finrank K (range R) : ℝ) ≤
      ∑ i, (finrank K (range (E i)) : ℝ) := by exact_mod_cast rank_budget R E h
  have top : ∑ i, (finrank K (range (E i)) : ℝ) ≤
      ∑ _i : I, 2 * binom * Real.exp (-gain) :=
    sum_le_sum (fun i _ => each i)
  rw [sum_const, card_univ, nsmul_eq_mul] at top
  have a := normal.trans (budget.trans top)
  apply le_of_mul_le_mul_left _ (mul_pos bp (Real.exp_pos (-gain)))
  rw [mul_assoc, ← Real.exp_add, show -gain + (gain-cost) = -cost by ring]
  nlinarith

end B0014.RankBudget

module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Valuation.Basic

@[expose] public noncomputable section

namespace B0194

open MvPolynomial Multiplicative
open scoped Classical

variable (σ F : Type*) [Field F]

def totalDegreeValuation : Valuation (MvPolynomial σ F) (WithZero (Multiplicative ℤ)) where
  toFun p := if p = 0 then 0 else ↑(ofAdd (p.totalDegree : ℤ))
  map_zero' := ite_eq_left rfl
  map_one' := by rw [ite_eq_right one_ne_zero, totalDegree_one, Nat.cast_zero]; rfl
  map_mul' p q := by
    by_cases hp : p = 0
    · simp [hp]
    by_cases hq : q = 0
    · simp [hq]
    rw [ite_eq_right (mul_ne_zero hp hq), ite_eq_right hp, ite_eq_right hq,
      totalDegree_mul_of_isDomain hp hq, Nat.cast_add, ofAdd_add, WithZero.coe_mul]
  map_add_le_max' p q := by
    by_cases hp : p = 0
    · rw [hp, zero_add]
      exact le_max_right _ _
    by_cases hq : q = 0
    · rw [hq, add_zero]
      exact le_max_left _ _
    split
    · exact zero_le
    rw [le_max_iff, WithZero.coe_le_coe,
      WithZero.coe_le_coe, ofAdd_le, ofAdd_le, Int.ofNat_le, Int.ofNat_le, ← le_max_iff]
    exact totalDegree_add p q

theorem totalDegreeValuation_apply {σ F : Type*} [Field F] {p : MvPolynomial σ F} (h : p ≠ 0) :
    totalDegreeValuation σ F p = ↑(ofAdd (p.totalDegree : ℤ)) :=
  ite_eq_right h

theorem finite_totalDegreeValuation [Finite σ] [Finite F] (b : WithZero (Multiplicative ℤ)) :
    {p | totalDegreeValuation σ F p ≤ b}.Finite := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, b ≤ ↑(ofAdd (n : ℤ)) := by
    cases b using WithZero.cases_on with
    | zero => exact ⟨0, zero_le⟩
    | coe a =>
      refine ⟨a.toAdd.toNat, WithZero.coe_le_coe.mpr ?_⟩
      change a.toAdd ≤ (a.toAdd.toNat : ℤ)
      omega
  let V := restrictTotalDegree σ F n
  have : Finite V := Module.finite_of_finite F
  refine (Set.toFinite (V : Set (MvPolynomial σ F))).subset ?_
  intro p hp
  change p ∈ restrictTotalDegree σ F n
  rw [mem_restrictTotalDegree]
  by_cases he : p = 0
  · simp [he]
  have h : totalDegreeValuation σ F p ≤ ↑(ofAdd (n : ℤ)) := le_trans hp hn
  rwa [totalDegreeValuation_apply he, WithZero.coe_le_coe, ofAdd_le, Int.ofNat_le] at h

theorem exists_polynomial_subalgebra (k : Type*) [Field k] [Algebra F k] (s : Set k)
    (hs : s.Finite) :
    ∃ (d : ℕ) (g : MvPolynomial (Fin d) F →ₐ[F] Algebra.adjoin F s),
      Function.Injective g ∧ g.Finite := by
  have : Finite s := hs.to_subtype
  exact exists_finite_inj_algHom_of_fg F (Algebra.adjoin F s)

end B0194

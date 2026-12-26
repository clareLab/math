module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace B0138

open Finset
open scoped BigOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]

open Classical in
theorem sum_addChar_linearMap {χ : AddChar K ℂ} (hχ : χ ≠ 1) (φ : V →ₗ[K] K) :
    ∑ v, χ (φ v) = if ∀ v, φ v = 0 then (Fintype.card V : ℂ) else 0 := by
  split_ifs with hφ
  · simp [hφ]
  · push Not at hφ
    obtain ⟨v₀, hv₀⟩ := hφ
    obtain ⟨a, ha⟩ := AddChar.ne_one_iff.1 hχ
    let ψ : AddChar V ℂ := χ.compAddMonoidHom φ.toAddMonoidHom
    have hne : ψ ≠ 0 := by
      rw [AddChar.ne_zero_iff]
      refine ⟨(a / φ v₀) • v₀, ?_⟩
      simp only [ψ, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, map_smul,
        smul_eq_mul, div_mul_cancel₀ _ hv₀]
      exact ha
    exact AddChar.sum_eq_zero_iff_ne_zero.2 hne

theorem sum_addChar_multilinearMap {χ : AddChar K ℂ} (hχ : χ ≠ 1) {e : ℕ}
    (T : (Fin (e + 1) → V) →ₘₗ[K] K) :
    ∑ h, χ (T h) = (Fintype.card V : ℂ) *
      (Nat.card {h : Fin e → V // ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0} : ℂ) := by
  classical
  let E : (Fin (e + 1) → V) ≃ (Fin e → V) × V :=
    { toFun := fun h => (Fin.init h, h (Fin.last e))
      invFun := fun q => Fin.snoc q.1 q.2
      left_inv := fun h => Fin.snoc_init_self h
      right_inv := fun q => by simp }
  rw [Fintype.sum_equiv E (fun h => χ (T h)) (fun q => χ (T (Fin.snoc q.1 q.2)))
    (fun h => by simp [E]), Fintype.sum_prod_type]
  have hinner : ∀ h' : Fin e → V, ∑ y, χ (T (Fin.snoc (α := fun _ => V) h' y)) =
      if ∀ y, T (Fin.snoc (α := fun _ => V) h' y) = 0 then (Fintype.card V : ℂ) else 0 := by
    intro h'
    have h1 := sum_addChar_linearMap hχ (T.toLinearMap (Fin.snoc h' 0) (Fin.last e))
    simpa only [MultilinearMap.toLinearMap_apply, Fin.update_snoc_last] using h1
  simp only [hinner]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem expect_addChar_multilinearMap {χ : AddChar K ℂ} (hχ : χ ≠ 1) {e : ℕ}
    (T : (Fin (e + 1) → V) →ₘₗ[K] K) :
    𝔼 h, χ (T h) =
      (Nat.card {h : Fin e → V // ∀ y, T (Fin.snoc (α := fun _ => V) h y) = 0} : ℂ) /
        (Fintype.card V : ℂ) ^ e := by
  rw [Finset.expect_eq_sum_div_card, sum_addChar_multilinearMap hχ, card_univ,
    Fintype.card_fun, Fintype.card_fin]
  have hV : (Fintype.card V : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  push_cast
  rw [pow_succ, mul_comm ((Fintype.card V : ℂ) ^ e), mul_div_mul_left _ _ hV]

end B0138

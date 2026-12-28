module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0034

open Finset
open scoped symmDiff

variable {n : ℕ}

theorem sum_compl_eq {M : Type*} [AddCommMonoid M] (f : Finset (Fin n) → M) :
    ∑ I, f Iᶜ = ∑ I, f I :=
  Fintype.sum_bijective (fun I => Iᶜ) compl_involutive.bijective _ _ fun _ => rfl

theorem sum_symmDiff_eq {M : Type*} [AddCommMonoid M] (f : Finset (Fin n) → M)
    (K : Finset (Fin n)) : ∑ I, f (I ∆ K) = ∑ I, f I :=
  Fintype.sum_bijective (fun I => I ∆ K)
    (Function.Involutive.bijective fun I => symmDiff_symmDiff_cancel_right K I) _ _ fun _ => rfl

theorem sum_const_finset (c : ℝ) : ∑ _I : Finset (Fin n), c = 2 ^ n * c := by
  rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem inter_symmDiff_eq {α : Type*} [DecidableEq α] (S X Y : Finset α) :
    S ∩ (X ∆ Y) = (S ∩ X) ∆ (S ∩ Y) := by
  ext x
  simp only [mem_inter, mem_symmDiff]
  tauto

end B0034

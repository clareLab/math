module

public import B0050.Approximation
public import B0050.Invertible
public import B0050.Counterexample
public import B0050.Statements.Main
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

namespace B0050

open Module

universe u

theorem rank_eq_finrank_range {F : Type u} [Field F] {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    M.rank = finrank F (LinearMap.range (Matrix.toLinAlgEquiv' M)) :=
  rfl

theorem commute_symm_and_rank_le {F : Type u} [Field F] {n : ℕ} {A B : Matrix (Fin n) (Fin n) F}
    {B' : Module.End F (Fin n → F)} (c : ℕ → ℕ)
    (hc : Matrix.toLinAlgEquiv' A * B' = B' * Matrix.toLinAlgEquiv' A)
    (hr : finrank F (LinearMap.range (Matrix.toLinAlgEquiv' B - B')) ≤
      c (minpoly F (Matrix.toLinAlgEquiv' A)).natDegree * finrank F (LinearMap.range
        (Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' B -
          Matrix.toLinAlgEquiv' B * Matrix.toLinAlgEquiv' A))) :
    A * Matrix.toLinAlgEquiv'.symm B' = Matrix.toLinAlgEquiv'.symm B' * A ∧
      (B - Matrix.toLinAlgEquiv'.symm B').rank ≤
        c (minpoly F A).natDegree * (A * B - B * A).rank := by
  refine ⟨Matrix.toLinAlgEquiv'.injective ?_, ?_⟩
  · rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact hc
  · rw [rank_eq_finrank_range, rank_eq_finrank_range, map_sub, AlgEquiv.apply_symm_apply,
      map_sub, map_mul, map_mul, ← minpoly.algEquiv_eq Matrix.toLinAlgEquiv' A]
    exact hr

theorem commutingApproximation : Statements.CommutingApproximation.{u} := by
  intro F _ n A B
  obtain ⟨B', hc, hr⟩ :=
    exists_commuting_approximation (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B)
  exact ⟨_, commute_symm_and_rank_le (fun q => (q + 1).choose 2) hc hr⟩

theorem invertibleCommutingApproximation : Statements.InvertibleCommutingApproximation.{u} := by
  intro F _ n A B hB
  obtain ⟨B', hu, hc, hr⟩ := exists_invertible_commuting_approximation
    (Matrix.toLinAlgEquiv' A) (Matrix.toLinAlgEquiv' B) (hB.map _)
  exact ⟨_, hu.map _, commute_symm_and_rank_le (fun q => (q + 2).choose 3) hc hr⟩

theorem not_forall_exists_commute_right {F : Type u} [Field F] {ε δ : ℝ} (hε : ε ≤ 1 / 4)
    (hδ : 0 < δ) : ¬∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
      ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ B' : Matrix (Fin n) (Fin n) F, A * B' = B' * A ∧ ((B - B').rank : ℝ) < ε * n := by
  intro H
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hmδ : 1 < (m : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hmδ)
  let e : Fin (2 * m) ⊕ Fin (2 * m) ≃ Fin (4 * m) := finSumFinEquiv.trans (finCongr (by ring))
  let φ := Matrix.reindexAlgEquiv F F e
  obtain ⟨B', hc, hr⟩ := H (4 * m) (φ (shiftUnipotent m F)) (φ (unipotentShift m F)) (by
    rw [← map_mul, ← map_mul, ← map_sub, Matrix.coe_reindexAlgEquiv, Matrix.rank_reindex,
      blockCommutator_rank m F hm1]
    push_cast
    linarith)
  have hc' : shiftUnipotent m F * φ.symm B' = φ.symm B' * shiftUnipotent m F := by
    apply φ.injective
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
    exact hc
  have h1 := le_rank_sub_of_commute_shiftUnipotent m F _ hc'
  have h2 : (unipotentShift m F - φ.symm B').rank = (φ (unipotentShift m F) - B').rank := by
    rw [← Matrix.rank_reindex e e, ← Matrix.coe_reindexAlgEquiv F F e, map_sub,
      AlgEquiv.apply_symm_apply]
  rw [h2] at h1
  have h3 : (m : ℝ) ≤ ((φ (unipotentShift m F) - B').rank : ℝ) := by exact_mod_cast h1
  push_cast at hr
  have h4 : ε * (4 * (m : ℝ)) ≤ 1 / 4 * (4 * m) := mul_le_mul_of_nonneg_right hε (by positivity)
  linarith

theorem not_forall_exists_commute_left {F : Type u} [Field F] {ε δ : ℝ} (hε : ε ≤ 1 / 4)
    (hδ : 0 < δ) : ¬∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) F),
      ((A * B - B * A).rank : ℝ) < δ * n →
        ∃ A' : Matrix (Fin n) (Fin n) F, A' * B = B * A' ∧ ((A - A').rank : ℝ) < ε * n :=
  fun H => not_forall_exists_commute_right hε hδ fun n A B h => by
    obtain ⟨B', hc, hr⟩ := H n B A (by rwa [← neg_sub, rank_neg])
    exact ⟨B', hc.symm, hr⟩

theorem oneSidedRankInstability : Statements.OneSidedRankInstability.{u} := by
  refine ⟨fun m hm F _ => ?_, fun F _ ε hε δ hδ =>
    ⟨not_forall_exists_commute_right hε hδ, not_forall_exists_commute_left hε hδ⟩⟩
  intro S U A B
  exact ⟨blockCommutator_rank m F hm, le_rank_sub_of_commute_shiftUnipotent m F,
    le_rank_sub_of_commute_unipotentShift m F⟩

end B0050

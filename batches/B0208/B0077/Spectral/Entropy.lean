module

public import B0077.Statements.Main
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

namespace B0077

open Finset
open scoped ComplexOrder

theorem sum_negMulLog_le_log_card {κ : Type*} [Fintype κ] (p : κ → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hsum : ∑ k, p k = 1) {N : ℕ} (hN : #{k | p k ≠ 0} ≤ N) :
    ∑ k, Real.negMulLog (p k) ≤ Real.log N := by
  set S : Finset κ := {k | p k ≠ 0} with hSdef
  have hS : ∑ k, Real.negMulLog (p k) = ∑ k ∈ S, Real.negMulLog (p k) := by
    rw [hSdef, Finset.sum_filter_of_ne]
    intro k _ hk h
    exact hk (by simp [h])
  have hS1 : ∑ k ∈ S, p k = 1 := by
    rw [hSdef, Finset.sum_filter_of_ne (fun k _ h => h), hsum]
  have hpos : 0 < #S := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hS1
    exact zero_ne_one hS1
  have hm : (0 : ℝ) < #S := by exact_mod_cast hpos
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := S) (w := fun _ => (1 : ℝ) / #S)
    (p := p) (fun _ _ => by positivity) (by simp [Finset.sum_const, hm.ne'])
    (fun k _ => Set.mem_Ici.mpr (hp k))
  simp only [smul_eq_mul, ← Finset.mul_sum, hS1, mul_one] at hJ
  rw [hS]
  have h1 : ∑ k ∈ S, Real.negMulLog (p k) ≤ #S * Real.negMulLog (1 / #S) := by
    calc ∑ k ∈ S, Real.negMulLog (p k)
        = #S * (1 / #S * ∑ k ∈ S, Real.negMulLog (p k)) := by field_simp
      _ ≤ #S * Real.negMulLog (1 / #S) := mul_le_mul_of_nonneg_left hJ hm.le
  calc ∑ k ∈ S, Real.negMulLog (p k) ≤ #S * Real.negMulLog (1 / #S) := h1
    _ = Real.log #S := by
      rw [Real.negMulLog, one_div, Real.log_inv]
      field_simp
    _ ≤ Real.log N := by
      apply Real.log_le_log hm
      exact_mod_cast hN

theorem vonNeumannEntropy_le_logb_rank {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) {R : ℕ} (hR : ρ.rank ≤ R) :
    vonNeumannEntropy ρ ≤ Real.logb 2 R := by
  have hH : ρ.IsHermitian := hρ.isHermitian
  rw [vonNeumannEntropy, dite_eq_left_of_eq_true (eq_true hH), ← Finset.sum_div, Real.logb]
  gcongr
  apply sum_negMulLog_le_log_card _ (fun k => hρ.eigenvalues_nonneg k)
  · have h := congrArg RCLike.re hH.trace_eq_sum_eigenvalues
    rw [htr] at h
    simp only [RCLike.one_re, map_sum, RCLike.ofReal_re] at h
    exact h.symm
  · rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hR
    exact hR

end B0077

module

public import B0124.Statements.Main
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0124

open Real Finset
open scoped RealInnerProductSpace

theorem inner_single_castLE {d m : ℕ} (h : m ≤ d) (a b : Fin m) :
    ⟪EuclideanSpace.single (Fin.castLE h a) (1 : ℝ),
      EuclideanSpace.single (Fin.castLE h b) (1 : ℝ)⟫ = if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases hab : a = b
  · simp [hab]
  · have : Fin.castLE h b ≠ Fin.castLE h a := fun e ↦ hab (Fin.castLE_injective h e).symm
    simp [hab]

theorem exists_isRegularSimplex {d k : ℕ} (hk : 2 ≤ k) (hkd : k ≤ d + 1) :
    ∃ v : Fin k → EuclideanSpace ℝ (Fin d), IsRegularSimplex v := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hmd : m ≤ d := by omega
  have hm0 : (0 : ℝ) < m := by
    have : 1 ≤ m := by omega
    exact_mod_cast this
  set u : Fin m → EuclideanSpace ℝ (Fin d) := fun a ↦
    EuclideanSpace.single (Fin.castLE hmd a) (1 : ℝ) with hu
  set S : EuclideanSpace ℝ (Fin d) := ∑ a, u a with hS
  set r : ℝ := √((m + 1 : ℕ) : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = m + 1 := by
    rw [hr, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  set c : ℝ := (1 + 1 / r) / m with hc
  have huu : ∀ a b, ⟪u a, u b⟫ = if a = b then 1 else 0 := inner_single_castLE hmd
  have huS : ∀ a, ⟪u a, S⟫ = 1 := fun a ↦ by
    rw [hS, inner_sum]
    simp [huu]
  have hSu : ∀ a, ⟪S, u a⟫ = 1 := fun a ↦ by rw [real_inner_comm]; exact huS a
  have hSS : ⟪S, S⟫ = m := by
    rw [hS, sum_inner]
    simp only [← hS, huS, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨Fin.lastCases ((1 / r) • S) fun a ↦ u a - c • S, fun i j ↦ ?_⟩
  have hk1 : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  rw [hk1]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, real_inner_smul_left, real_inner_smul_right, hSS, ite_true]
      field_simp
      rw [hr2]
      ring
    | cast b =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, real_inner_smul_left,
        inner_sub_right, real_inner_smul_right, hSu, hSS]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h (Fin.castSucc_lt_last b).ne']
      field_simp
      rw [hc]
      field_simp
      rw [hr2]
      ring
  | cast a =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, real_inner_smul_right,
        inner_sub_left, real_inner_smul_left, huS, hSS]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h (Fin.castSucc_lt_last a).ne]
      field_simp
      rw [hc]
      field_simp
      rw [hr2]
      ring
    | cast b =>
      simp only [Fin.lastCases_castSucc, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, huu, huS, hSu, hSS, Fin.castSucc_inj]
      have e : c ^ 2 * m - 2 * c = -(1 / (m + 1)) := by
        rw [hc]
        field_simp
        linear_combination (-1 : ℝ) * hr2
      split_ifs <;> linear_combination e

end B0124

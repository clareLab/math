module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Selberg

def nspOp (q g : ℝ → ℂ) : ℝ → ℂ := fun y => -deriv (fun t => g t * q t) y

def nspConst (cg cq : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => cg
  | N + 1 => fun m => ∑ i ∈ Finset.range (m + 2),
      ((m + 1).choose i : ℝ) * nspConst cg cq N i * cq (m + 1 - i)

theorem nspConst_nonneg {cg cq : ℕ → ℝ} (hg : ∀ m, 0 ≤ cg m) (hq : ∀ m, 0 ≤ cq m) :
    ∀ N m, 0 ≤ nspConst cg cq N m := by
  intro N
  induction N with
  | zero => exact hg
  | succ N ih =>
    intro m
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih i)) (hq _))

theorem nspOp_contDiffAt {q g : ℝ → ℂ} {y : ℝ} (hg : ContDiffAt ℝ ∞ g y)
    (hq : ContDiffAt ℝ ∞ q y) : ContDiffAt ℝ ∞ (nspOp q g) y := by
  have h : ContDiffAt ℝ ∞ (fun t => g t * q t) y := hg.mul hq
  have h2 : ContDiffAt ℝ ∞ (deriv (fun t => g t * q t)) y := h.derivWithin (by simp)
  exact h2.neg

theorem nspOp_eq_zero {q g : ℝ → ℂ} {V : Set ℝ} (hV : IsOpen V) (hg : ∀ y ∈ V, g y = 0) :
    ∀ y ∈ V, nspOp q g y = 0 := by
  intro y hy
  have h : (fun t => g t * q t) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
    filter_upwards [hV.mem_nhds hy] with t ht
    simp [hg t ht]
  simp [nspOp, h.deriv_eq]

theorem nspOp_iteratedDeriv {q g : ℝ → ℂ} {y : ℝ} (hg : ContDiffAt ℝ ∞ g y)
    (hq : ContDiffAt ℝ ∞ q y) (m : ℕ) :
    iteratedDeriv m (nspOp q g) y = -∑ i ∈ Finset.range (m + 2),
      ((m + 1).choose i : ℂ) * iteratedDeriv i g y * iteratedDeriv (m + 1 - i) q y := by
  have h1 : iteratedDeriv m (nspOp q g) y = -iteratedDeriv m (deriv (fun t => g t * q t)) y :=
    iteratedDeriv_fun_neg m _ y
  rw [h1, ← iteratedDeriv_succ', iteratedDeriv_fun_mul (hg.of_le (by simp)) (hq.of_le (by simp))]

theorem nspOp_integral {α β : ℝ} (hαβ : α ≤ β) {q g W w' : ℝ → ℂ}
    (hg : ∀ y ∈ Icc α β, ContDiffAt ℝ ∞ g y) (hq : ∀ y ∈ Icc α β, ContDiffAt ℝ ∞ q y)
    (hgα : g α = 0) (hgβ : g β = 0)
    (hW : ∀ y ∈ Icc α β, HasDerivAt W (w' y) y) (hw' : ContinuousOn w' (Icc α β))
    (hqw : ∀ y ∈ Icc α β, q y * w' y = W y) :
    ∫ y in α..β, g y * W y = ∫ y in α..β, nspOp q g y * W y := by
  have hF : ∀ y ∈ Icc α β, ContDiffAt ℝ ∞ (fun t => g t * q t) y :=
    fun y hy => (hg y hy).mul (hq y hy)
  have hFd : ∀ y ∈ uIcc α β, HasDerivAt (fun t => g t * q t) (deriv (fun t => g t * q t) y) y := by
    intro y hy
    rw [uIcc_of_le hαβ] at hy
    exact ((hF y hy).differentiableAt (by simp)).hasDerivAt
  have hFc : ContinuousOn (deriv (fun t => g t * q t)) (uIcc α β) := by
    rw [uIcc_of_le hαβ]
    intro y hy
    exact ((hF y hy).derivWithin (m := ∞) (by simp)).continuousAt.continuousWithinAt
  have hWd : ∀ y ∈ uIcc α β, HasDerivAt W (w' y) y := by
    intro y hy
    rw [uIcc_of_le hαβ] at hy
    exact hW y hy
  have hw'' : ContinuousOn w' (uIcc α β) := by rw [uIcc_of_le hαβ]; exact hw'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hFd hWd
    hFc.intervalIntegrable hw''.intervalIntegrable
  have h1 : ∫ y in α..β, g y * W y = ∫ y in α..β, (g y * q y) * w' y := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [uIcc_of_le hαβ] at hy
    rw [mul_assoc, hqw y hy]
  rw [h1, hibp, hgα, hgβ]
  simp only [zero_mul, sub_zero, zero_sub, nspOp]
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext y
  ring

theorem nsp_iterate {α β : ℝ} (hαβ : α ≤ β) {V : Set ℝ} (hV : IsOpen V) (hαV : α ∈ V)
    (hβV : β ∈ V) {g q W w' : ℝ → ℂ} {cg cq : ℕ → ℝ} {A Q r : ℝ}
    (hg : ∀ y ∈ Icc α β, ContDiffAt ℝ ∞ g y) (hq : ∀ y ∈ Icc α β, ContDiffAt ℝ ∞ q y)
    (hgV : ∀ y ∈ V, g y = 0)
    (hgb : ∀ m : ℕ, ∀ y ∈ Icc α β, ‖iteratedDeriv m g y‖ ≤ cg m * A * r ^ m)
    (hqb : ∀ m : ℕ, ∀ y ∈ Icc α β, ‖iteratedDeriv m q y‖ ≤ cq m * Q * r ^ m)
    (hW : ∀ y ∈ Icc α β, HasDerivAt W (w' y) y) (hw' : ContinuousOn w' (Icc α β))
    (hqw : ∀ y ∈ Icc α β, q y * w' y = W y) (N : ℕ) :
    (∀ y ∈ Icc α β, ContDiffAt ℝ ∞ ((nspOp q)^[N] g) y) ∧
    (∀ y ∈ V, (nspOp q)^[N] g y = 0) ∧
    (∀ m : ℕ, ∀ y ∈ Icc α β,
      ‖iteratedDeriv m ((nspOp q)^[N] g) y‖ ≤ nspConst cg cq N m * A * (Q * r) ^ N * r ^ m) ∧
    ∫ y in α..β, g y * W y = ∫ y in α..β, (nspOp q)^[N] g y * W y := by
  induction N with
  | zero =>
    refine ⟨hg, hgV, fun m y hy => ?_, rfl⟩
    simpa [nspConst] using hgb m y hy
  | succ N ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    set f := (nspOp q)^[N] g
    refine ⟨fun y hy => nspOp_contDiffAt (h1 y hy) (hq y hy), nspOp_eq_zero hV h2,
      fun m y hy => ?_, ?_⟩
    · rw [nspOp_iteratedDeriv (h1 y hy) (hq y hy), norm_neg]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i ∈ Finset.range (m + 2),
          ‖((m + 1).choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (m + 1 - i) q y‖ ≤
            ((m + 1).choose i : ℝ) * nspConst cg cq N i * cq (m + 1 - i) *
              (A * (Q * r) ^ (N + 1) * r ^ m) := by
        intro i hi
        have hi' : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul, norm_mul, Complex.norm_natCast]
        have ha := h3 i y hy
        have hb := hqb (m + 1 - i) y hy
        have hp : r ^ i * r ^ (m + 1 - i) = r ^ (m + 1) := by
          rw [← pow_add, Nat.add_sub_cancel' hi']
        calc ((m + 1).choose i : ℝ) * ‖iteratedDeriv i f y‖ * ‖iteratedDeriv (m + 1 - i) q y‖
            ≤ ((m + 1).choose i : ℝ) * (nspConst cg cq N i * A * (Q * r) ^ N * r ^ i) *
                (cq (m + 1 - i) * Q * r ^ (m + 1 - i)) := by
              apply mul_le_mul _ hb (norm_nonneg _)
              · exact mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans ha)
              · exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)
          _ = ((m + 1).choose i : ℝ) * nspConst cg cq N i * cq (m + 1 - i) *
                (A * (Q * r) ^ N * Q * (r ^ i * r ^ (m + 1 - i))) := by ring
          _ = ((m + 1).choose i : ℝ) * nspConst cg cq N i * cq (m + 1 - i) *
                (A * (Q * r) ^ (N + 1) * r ^ m) := by rw [hp]; ring
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← Finset.sum_mul]
      simp only [nspConst]
      ring
    · rw [h4]
      have hfα : f α = 0 := h2 α hαV
      have hfβ : f β = 0 := h2 β hβV
      exact nspOp_integral hαβ h1 hq hfα hfβ hW hw' hqw

theorem nsp_bound {α β : ℝ} (hαβ : α ≤ β) {V : Set ℝ} (hV : IsOpen V) (hαV : α ∈ V)
    (hβV : β ∈ V) {g q W w' : ℝ → ℂ} {cg cq : ℕ → ℝ} {A Q r MW : ℝ}
    (hg : ∀ y ∈ Icc α β, ContDiffAt ℝ ∞ g y) (hq : ∀ y ∈ Icc α β, ContDiffAt ℝ ∞ q y)
    (hgV : ∀ y ∈ V, g y = 0)
    (hgb : ∀ m : ℕ, ∀ y ∈ Icc α β, ‖iteratedDeriv m g y‖ ≤ cg m * A * r ^ m)
    (hqb : ∀ m : ℕ, ∀ y ∈ Icc α β, ‖iteratedDeriv m q y‖ ≤ cq m * Q * r ^ m)
    (hW : ∀ y ∈ Icc α β, HasDerivAt W (w' y) y) (hw' : ContinuousOn w' (Icc α β))
    (hqw : ∀ y ∈ Icc α β, q y * w' y = W y) (hWb : ∀ y ∈ Icc α β, ‖W y‖ ≤ MW) (N : ℕ) :
    ‖∫ y in α..β, g y * W y‖ ≤ (β - α) * (MW * (nspConst cg cq N 0 * A * (Q * r) ^ N)) := by
  obtain ⟨_, _, h3, h4⟩ :=
    nsp_iterate hαβ hV hαV hβV hg hq hgV hgb hqb hW hw' hqw N
  rw [h4]
  have hb : ∀ y ∈ Set.uIoc α β, ‖(nspOp q)^[N] g y * W y‖ ≤ MW * (nspConst cg cq N 0 * A * (Q * r) ^ N) := by
    intro y hy
    rw [uIoc_of_le hαβ] at hy
    have hy' : y ∈ Icc α β := Ioc_subset_Icc_self hy
    have ha := h3 0 y hy'
    simp only [iteratedDeriv_zero, pow_zero, mul_one] at ha
    rw [norm_mul, mul_comm MW]
    exact mul_le_mul ha (hWb y hy') (norm_nonneg _) ((norm_nonneg _).trans ha)
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rwa [abs_of_nonneg (sub_nonneg.mpr hαβ), mul_comm] at this

end Selberg

module

public import B0056.Box.Energy
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0056

open Finset Filter Topology
open scoped BigOperators ComplexConjugate

noncomputable section

theorem le_of_forall_mul_pow_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (h : ∀ N : ℕ, c * b ^ N ≤ a ^ N) : b ≤ a := by
  by_contra hlt
  have hab : a < b := not_le.1 hlt
  have hb0 : 0 < b := lt_of_le_of_lt ha hab
  have hr0 : 0 ≤ a / b := div_nonneg ha hb
  have hr1 : a / b < 1 := (div_lt_one hb0).2 hab
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  have h1 := h N
  have h2 : c ≤ (a / b) ^ N := by
    rw [div_pow, le_div_iff₀ (pow_pos hb0 N)]
    exact h1
  linarith

theorem expect_prod_pi {A B K : Type*} [Fintype A] [Fintype B] [Field K] [CharZero K] (N : ℕ)
    (φ : Fin N → A × B → K) :
    𝔼 z : (Fin N → A) × (Fin N → B), ∏ k, φ k (z.1 k, z.2 k) = ∏ k, 𝔼 w, φ k w := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Fintype.sum_prod_type]
  have h1 : ∀ x : Fin N → A, ∑ y : Fin N → B, ∏ k, φ k (x k, y k) =
      ∏ k, ∑ b, φ k (x k, b) := fun x => (Fintype.prod_sum (fun k b => φ k (x k, b))).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun k a => ∑ b, φ k (a, b))]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
  · simp [Fintype.card_prod, Fintype.card_fin, mul_pow]

variable {A B : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup B] [Fintype B]
  [DecidableEq B]

def tensorPower (N : ℕ) (g : A × B → ℂ) : (Fin N → A) × (Fin N → B) → ℂ :=
  fun z => ∏ k, g (z.1 k, z.2 k)

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem mulDeriv_prod {N : ℕ} (G : Fin N → A × B → ℂ) (c : (Fin N → A) × (Fin N → B)) :
    mulDeriv c (fun z => ∏ k, G k (z.1 k, z.2 k)) =
      fun z => ∏ k, mulDeriv (c.1 k, c.2 k) (G k) (z.1 k, z.2 k) := by
  funext z
  simp only [mulDeriv, map_prod, ← Finset.prod_mul_distrib, Prod.fst_add, Prod.snd_add,
    Pi.add_apply, Prod.mk_add_mk]

omit [DecidableEq A] [DecidableEq B] in
theorem boxCoeff_tensorPower (N : ℕ) (g : A × B → ℂ) (a : Fin N → A) (b : Fin N → B) :
    boxCoeff (tensorPower N g) a b = ∏ k, boxCoeff g (a k) (b k) := by
  rw [boxCoeff, show tensorPower N g = fun z => ∏ k, g (z.1 k, z.2 k) from rfl,
    mulDeriv_prod]
  simp only [Pi.zero_apply]
  rw [mulDeriv_prod (fun k => mulDeriv (a k, 0) g)]
  simp only [Pi.zero_apply]
  exact expect_prod_pi N (fun k => mulDeriv ((0 : A), b k) (mulDeriv (a k, (0 : B)) g))

omit [DecidableEq A] [DecidableEq B] in
theorem boxAvg_tensorPower (N : ℕ) (g : A × B → ℂ) :
    boxAvg (tensorPower N g) = boxAvg g ^ N := by
  simp only [boxAvg, boxCoeff_tensorPower]
  rw [← expect_prod_type (f := fun z : (Fin N → A) × (Fin N → B) =>
    ∏ k, boxCoeff g (z.1 k) (z.2 k))]
  rw [expect_prod_pi N (fun _ w => boxCoeff g w.1 w.2), prod_const, card_univ, Fintype.card_fin,
    expect_prod_type]

omit [DecidableEq A] [DecidableEq B] in
theorem boxMeanSq_tensorPower (N : ℕ) (g : A × B → ℂ) :
    boxMeanSq (tensorPower N g) = boxMeanSq g ^ N := by
  simp only [boxMeanSq, boxCoeff_tensorPower, norm_prod, ← Finset.prod_pow]
  rw [← expect_prod_type (f := fun z : (Fin N → A) × (Fin N → B) =>
    ∏ k, ‖boxCoeff g (z.1 k) (z.2 k)‖ ^ 2)]
  rw [expect_prod_pi N (fun _ w => ‖boxCoeff g w.1 w.2‖ ^ 2), prod_const, card_univ,
    Fintype.card_fin, expect_prod_type]

theorem boxMeanSq_pow_le_re_boxAvg (m : ℕ) (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (g : A × B → ℂ) (hg : ∀ z, ‖g z‖ ≤ 1) :
    boxMeanSq g ^ (40 * largeFiberExponent m + 5) ≤ (boxAvg g).re := by
  have hρ0 : 0 ≤ boxMeanSq g :=
    Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
  refine le_of_forall_mul_pow_le _ _ ((1 / 2) ^ (64 * largeFiberExponent m + 8))
    (re_boxAvg_nonneg g) (pow_nonneg hρ0 _) (by positivity) fun N => ?_
  have hA' : ∀ a : Fin N → A, m • a = 0 := fun a => funext fun k => hA (a k)
  have hB' : Function.Injective (fun b : Fin N → B => m • b) := fun b b' h =>
    funext fun k => hB (congrFun h k)
  have hg' : ∀ z, ‖tensorPower N g z‖ ≤ 1 := fun z =>
    norm_prod_le_one _ _ fun k _ => hg _
  have h := half_pow_mul_boxMeanSq_pow_le_re_boxAvg m hA' hB' (tensorPower N g) hg'
  rw [boxMeanSq_tensorPower, boxAvg_tensorPower, boxAvg_eq_re g, ← Complex.ofReal_pow,
    Complex.ofReal_re, ← pow_mul, mul_comm N, pow_mul] at h
  exact h

end

end B0056

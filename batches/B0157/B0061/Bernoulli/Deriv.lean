module

public import B0061.Bernoulli.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

namespace B0061

open Finset

variable {α : Type*} [DecidableEq α]

theorem grad_erase (φ : Finset α → ℝ) (x : α) (S : Finset α) :
    grad φ x (S.erase x) = grad φ x S := by
  simp only [grad, Finset.insert_erase_eq_insert, Finset.erase_idem]

theorem hasDerivAt_bern (Ω : Finset α) (φ : Finset α → ℝ) (p : ℝ) :
    HasDerivAt (fun p => bern p Ω φ) (∑ x ∈ Ω, bern p Ω (grad φ x)) p := by
  induction Ω using Finset.induction_on generalizing φ with
  | empty =>
    simp only [bern_empty, Finset.sum_empty]
    exact hasDerivAt_const p (φ ∅)
  | insert x Ω hx ih =>
    have hfun : (fun p => bern p (insert x Ω) φ) =
        fun p => p * bern p Ω (fun S => φ (insert x S)) + (1 - p) * bern p Ω φ :=
      funext fun p => bern_insert hx p φ
    rw [hfun]
    have h := (hasDerivAt_id' (x := p)).mul (ih (fun S => φ (insert x S))) |>.add
      (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id' (x := p))).mul (ih φ))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    have e1 : bern p (insert x Ω) (grad φ x) =
        bern p Ω (fun S => φ (insert x S)) - bern p Ω φ := by
      rw [bern_insert hx]
      have h1 : ∀ S ⊆ Ω, grad φ x (insert x S) = φ (insert x S) - φ S := fun S hS => by
        rw [grad, Finset.insert_idem, Finset.erase_insert fun h => hx (hS h)]
      have h2 : ∀ S ⊆ Ω, grad φ x S = φ (insert x S) - φ S := fun S hS => by
        rw [grad, Finset.erase_eq_of_notMem fun h => hx (hS h)]
      rw [bern_congr h1, bern_congr h2, bern_sub]
      ring
    have e2 : ∀ y ∈ Ω, bern p (insert x Ω) (grad φ y) =
        p * bern p Ω (grad (fun S => φ (insert x S)) y) + (1 - p) * bern p Ω (grad φ y) := by
      intro y hy
      have hxy : x ≠ y := fun h => hx (h ▸ hy)
      have hf : (fun S => grad φ y (insert x S)) = grad (fun S => φ (insert x S)) y := by
        funext S
        rw [grad, grad, Finset.insert_comm, Finset.erase_insert_of_ne hxy]
      rw [bern_insert hx, hf]
    rw [Finset.sum_insert hx, e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring

theorem continuous_bern (Ω : Finset α) (φ : Finset α → ℝ) : Continuous fun p => bern p Ω φ :=
  continuous_iff_continuousAt.mpr fun p => (hasDerivAt_bern Ω φ p).continuousAt

theorem integral_sum_bern_grad (Ω : Finset α) (φ : Finset α → ℝ) (a b : ℝ) :
    ∫ p in a..b, ∑ x ∈ Ω, bern p Ω (grad φ x) = bern b Ω φ - bern a Ω φ := by
  have hc : Continuous fun p => ∑ x ∈ Ω, bern p Ω (grad φ x) :=
    continuous_finsetSum Ω fun x _ => continuous_bern Ω (grad φ x)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hasDerivAt_bern Ω φ p)
    (hc.intervalIntegrable a b)

end B0061

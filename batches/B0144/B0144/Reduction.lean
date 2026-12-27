module

public import B0144.Statements.Main
public import Mathlib.Algebra.BigOperators.Field

@[expose] public noncomputable section

open Finset

namespace B0144

open Statements

variable {V W : Type*}

noncomputable def pairCost (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (f : V → W) (v v' : V) : ℝ :=
  |G.adjMatrix ℝ v v' - H.adjMatrix ℝ (f v) (f v')|

noncomputable def halfIntegralPairCost (G : SimpleGraph V)
    (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W) (v v' : V) : ℝ :=
  (|G.adjMatrix ℝ v v' - H.adjMatrix ℝ (σ v) (σ v')| +
      |G.adjMatrix ℝ v v' - H.adjMatrix ℝ (σ v) (τ v')| +
      |G.adjMatrix ℝ v v' - H.adjMatrix ℝ (τ v) (σ v')| +
      |G.adjMatrix ℝ v v' - H.adjMatrix ℝ (τ v) (τ v')|) / 4

def editCost [Fintype V] (A B : V → V → ℝ) (ρ : V → V) : ℝ :=
  ∑ v, ∑ v', |A v v' - B (ρ v) (ρ v')|

def meanPairCost (π : Equiv.Perm V) (A B : V → V → ℝ) (v v' : V) : ℝ :=
  (|A v v' - B v v'| + |A v v' - B v (π v')| + |A v v' - B (π v) v'| +
    |A v v' - B (π v) (π v')|) / 4

theorem card_sq_mul_deltaEd_le [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : V ≃ W) :
    (Fintype.card V : ℝ) ^ 2 * deltaEd G H ≤ costPerm G H φ := by
  have h0 : 0 ≤ costPerm G H φ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  unfold deltaEd
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · simp [h, h0]
  · have hc : (Fintype.card V : ℝ) ^ 2 ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hc]
    exact ciInf_le (Set.finite_range _).bddBelow φ

theorem card_sq_mul_deltaEd_le_editCost [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (σ : V ≃ W) (ρ : Equiv.Perm V) :
    (Fintype.card V : ℝ) ^ 2 * deltaEd G H ≤
      editCost (G.adjMatrix ℝ) (fun v v' => H.adjMatrix ℝ (σ v) (σ v')) ρ :=
  card_sq_mul_deltaEd_le G H (ρ.trans σ)

theorem sum_mul_indicator_add [Fintype W] [DecidableEq W] (g : W → ℝ) (a b : W) :
    ∑ w, g w * ((if w = a then 1 else 0) + (if w = b then 1 else 0)) = g a + g b := by
  simp [mul_add, Finset.sum_add_distrib]

theorem card_sq_mul_costOT [Fintype V] [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W) :
    (Fintype.card V : ℝ) ^ 2 * costOT G H (halfIntegralCoupling σ τ) =
      ∑ v, ∑ v', halfIntegralPairCost G H σ τ v v' := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h
    simp [costOT]
  · have hN : (Fintype.card V : ℝ) ≠ 0 := by positivity
    unfold costOT
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v' _ => ?_
    set k : ℝ := 2 * (Fintype.card V : ℝ)
    set F : W → W → ℝ := fun w w' => |G.adjMatrix ℝ v v' - H.adjMatrix ℝ w w'|
    have e1 : ∀ w w', |G.adjMatrix ℝ v v' - H.adjMatrix ℝ w w'| *
        halfIntegralCoupling σ τ v w * halfIntegralCoupling σ τ v' w' =
        ((F w w' * ((if w' = σ v' then 1 else 0) + (if w' = τ v' then 1 else 0))) *
          ((if w = σ v then 1 else 0) + (if w = τ v then 1 else 0))) / k ^ 2 := by
      intro w w'
      simp only [halfIntegralCoupling, F, k]
      ring
    simp_rw [e1, ← Finset.sum_div]
    simp_rw [← Finset.sum_mul, sum_mul_indicator_add]
    simp only [F, k, halfIntegralPairCost]
    field_simp
    ring

theorem deltaEd_le_of_le [Fintype V] [Fintype W] [DecidableEq W] (G : SimpleGraph V)
    (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (σ τ : V ≃ W) (κ : ℝ)
    (h : (Fintype.card V : ℝ) ^ 2 * deltaEd G H ≤
      κ * ∑ v, ∑ v', halfIntegralPairCost G H σ τ v v') :
    deltaEd G H ≤ κ * costOT G H (halfIntegralCoupling σ τ) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    simp [deltaEd, costOT]
  · rw [← card_sq_mul_costOT, ← mul_assoc, mul_comm κ, mul_assoc] at h
    exact le_of_mul_le_mul_left h (by positivity)

theorem halfIntegralPairCost_eq (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (σ τ : V ≃ W) (v v' : V) :
    halfIntegralPairCost G H σ τ v v' = meanPairCost (τ.trans σ.symm) (G.adjMatrix ℝ)
      (fun v v' => H.adjMatrix ℝ (σ v) (σ v')) v v' := by
  simp [halfIntegralPairCost, meanPairCost]

theorem pairCost_comp (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (σ : V ≃ W) (ρ : V → V) (v v' : V) :
    pairCost G H (σ ∘ ρ) v v' = |G.adjMatrix ℝ v v' - H.adjMatrix ℝ (σ (ρ v)) (σ (ρ v'))| :=
  rfl

theorem pairCost_eq_trans (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (σ τ : V ≃ W) (v v' : V) :
    pairCost G H τ v v' = |G.adjMatrix ℝ v v' -
      H.adjMatrix ℝ (σ ((τ.trans σ.symm) v)) (σ ((τ.trans σ.symm) v'))| := by
  simp [pairCost]

end B0144

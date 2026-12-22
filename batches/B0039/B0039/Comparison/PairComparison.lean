module

public import B0039.Comparison.PairLaws

@[expose] public section

namespace B0039

open Real

noncomputable section

section Kernels

variable {V : Type*} [Fintype V] [DecidableEq V]

def pairKernel (w : V × V → ℝ) (ν : V → ℝ) : Matrix V V ℝ := fun x y =>
  if ν x = 0 then (if x = y then 1 else 0) else w (x, y) / ν x

omit [Fintype V] in
theorem pairKernel_apply (w : V × V → ℝ) (ν : V → ℝ) (x y : V) :
    pairKernel w ν x y = if ν x = 0 then (if x = y then 1 else 0) else w (x, y) / ν x := rfl

variable {w : V × V → ℝ} {ν : V → ℝ}

omit [DecidableEq V] in
theorem pair_zero_of_marg (hw : ∀ p, 0 ≤ w p) (hm : ∀ x, marg w x = ν x) {x : V} (hx : ν x = 0)
    (y : V) : w (x, y) = 0 := by
  have h := hm x
  rw [hx] at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => hw (x, y'))).1 h y (Finset.mem_univ y)

theorem mul_pairKernel (hw : ∀ p, 0 ≤ w p) (hm : ∀ x, marg w x = ν x) (x y : V) :
    ν x * pairKernel w ν x y = w (x, y) := by
  rw [pairKernel_apply]
  split_ifs with hx
  · rw [hx, zero_mul, pair_zero_of_marg hw hm hx y]
  · rw [hx, zero_mul, pair_zero_of_marg hw hm hx y]
  · exact mul_div_cancel₀ _ hx

theorem isStoch_pairKernel (hw : ∀ p, 0 ≤ w p) (hm : ∀ x, marg w x = ν x)
    (hν : ∀ x, 0 ≤ ν x) : IsStoch (pairKernel w ν) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [pairKernel_apply]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
    · exact div_nonneg (hw _) (hν x)
  · by_cases hx : ν x = 0
    · have e : ∀ y, pairKernel w ν x y = if x = y then 1 else 0 := fun y => by
        rw [pairKernel_apply, ite_eq_left hx]
      simp [e]
    · have e : ∀ y, pairKernel w ν x y = w (x, y) / ν x := fun y => by
        rw [pairKernel_apply, ite_eq_right hx]
      simp only [e]
      rw [← Finset.sum_div]
      have h1 : ∑ y, w (x, y) = ν x := hm x
      rw [h1, div_self hx]

theorem isStat_pairKernel (hw : ∀ p, 0 ≤ w p) (hm : ∀ x, marg w x = ν x)
    (hsym : ∀ x y, w (x, y) = w (y, x)) : IsStat ν (pairKernel w ν) := by
  intro y
  rw [Finset.sum_congr rfl fun x _ => mul_pairKernel hw hm x y,
    Finset.sum_congr rfl fun x _ => hsym x y]
  exact hm y

theorem kEnergy_pairKernel (hw : ∀ p, 0 ≤ w p) (hm : ∀ x, marg w x = ν x) {X : Type*}
    [PseudoMetricSpace X] (f : V → X) : kEnergy ν (pairKernel w ν) f = energy w f := by
  unfold kEnergy energy
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_pairKernel hw hm x y]

theorem kEnt_pairKernel (hm : ∀ x, marg w x = ν x) :
    kEnt ν (pairKernel w ν) = condEntropy w := by
  rw [condEntropy_eq]
  unfold kEnt
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hm x]
  by_cases hx : ν x = 0
  · rw [hx, zero_mul, zero_mul]
  · congr 2
    funext y
    rw [pairKernel_apply, ite_eq_right hx]
    unfold condLaw
    rw [hm x]

end Kernels

section Mixtures

variable {V : Type*} [Fintype V]

theorem condEntropy_half_ge {w₁ w₂ : V × V → ℝ} (h1 : ∀ p, 0 ≤ w₁ p) (h2 : ∀ p, 0 ≤ w₂ p) :
    condEntropy w₁ / 2 + condEntropy w₂ / 2 ≤ condEntropy (fun p => (w₁ p + w₂ p) / 2) := by
  have h3 : ∀ p, 0 ≤ (w₁ p + w₂ p) / 2 := fun p => by
    have := h1 p
    have := h2 p
    positivity
  rw [condEntropy_eq_rowG h1, condEntropy_eq_rowG h2, condEntropy_eq_rowG h3]
  have hl := Real.log_pos one_lt_two
  have hrow : ∀ x, rowG (fun y => w₁ (x, y)) / log 2 / 2 + rowG (fun y => w₂ (x, y)) / log 2 / 2 ≤
      rowG (fun y => (w₁ (x, y) + w₂ (x, y)) / 2) / log 2 := by
    intro x
    have h := rowG_concave (fun y => h1 (x, y)) (fun y => h2 (x, y))
    calc rowG (fun y => w₁ (x, y)) / log 2 / 2 + rowG (fun y => w₂ (x, y)) / log 2 / 2
        = (rowG (fun y => w₁ (x, y)) / 2 + rowG (fun y => w₂ (x, y)) / 2) / log 2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h hl.le
  calc (∑ x, rowG (fun y => w₁ (x, y)) / log 2) / 2 +
        (∑ x, rowG (fun y => w₂ (x, y)) / log 2) / 2
      = ∑ x, (rowG (fun y => w₁ (x, y)) / log 2 / 2 +
          rowG (fun y => w₂ (x, y)) / log 2 / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun x _ => hrow x

theorem condEntropy_half_le {w₁ w₂ : V × V → ℝ} (h1 : ∀ p, 0 ≤ w₁ p) (h2 : ∀ p, 0 ≤ w₂ p) :
    condEntropy (fun p => (w₁ p + w₂ p) / 2) ≤
      condEntropy w₁ / 2 + condEntropy w₂ / 2 +
        ((∑ p, w₁ p) / 2 + (∑ p, w₂ p) / 2) / log 2 := by
  have h3 : ∀ p, 0 ≤ (w₁ p + w₂ p) / 2 := fun p => by
    have := h1 p
    have := h2 p
    positivity
  rw [condEntropy_eq_rowG h1, condEntropy_eq_rowG h2, condEntropy_eq_rowG h3]
  have hl := Real.log_pos one_lt_two
  have hrow : ∀ x, rowG (fun y => (w₁ (x, y) + w₂ (x, y)) / 2) / log 2 ≤
      rowG (fun y => w₁ (x, y)) / log 2 / 2 + rowG (fun y => w₂ (x, y)) / log 2 / 2 +
        ((∑ y, w₁ (x, y)) / 2 + (∑ y, w₂ (x, y)) / 2) / log 2 := by
    intro x
    have h := rowG_mix_le (fun y => h1 (x, y)) (fun y => h2 (x, y))
    calc rowG (fun y => (w₁ (x, y) + w₂ (x, y)) / 2) / log 2
        ≤ (rowG (fun y => w₁ (x, y)) / 2 + rowG (fun y => w₂ (x, y)) / 2 +
            ((∑ y, w₁ (x, y)) / 2 + (∑ y, w₂ (x, y)) / 2)) / log 2 :=
          div_le_div_of_nonneg_right h hl.le
      _ = _ := by ring
  have e1 : ∑ p, w₁ p = ∑ x, ∑ y, w₁ (x, y) := Fintype.sum_prod_type _
  have e2 : ∑ p, w₂ p = ∑ x, ∑ y, w₂ (x, y) := Fintype.sum_prod_type _
  calc ∑ x, rowG (fun y => (w₁ (x, y) + w₂ (x, y)) / 2) / log 2
      ≤ ∑ x, (rowG (fun y => w₁ (x, y)) / log 2 / 2 + rowG (fun y => w₂ (x, y)) / log 2 / 2 +
          ((∑ y, w₁ (x, y)) / 2 + (∑ y, w₂ (x, y)) / 2) / log 2) :=
        Finset.sum_le_sum fun x _ => hrow x
    _ = _ := by
        rw [e1, e2]
        simp only [Finset.sum_add_distrib, ← Finset.sum_div]

theorem energy_swap {X : Type*} [PseudoMetricSpace X] (w : V × V → ℝ) (f : V → X) :
    energy (fun p => w p.swap) f = energy w f := by
  unfold energy
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [dist_comm]; rfl

theorem energy_half_add {X : Type*} [PseudoMetricSpace X] (w₁ w₂ : V × V → ℝ) (f : V → X) :
    energy (fun p => (w₁ p + w₂ p) / 2) f = energy w₁ f / 2 + energy w₂ f / 2 := by
  unfold energy
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem energy_nonneg {X : Type*} [PseudoMetricSpace X] {w : V × V → ℝ} (hw : ∀ p, 0 ≤ w p)
    (f : V → X) : 0 ≤ energy w f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

end Mixtures

end

end B0039

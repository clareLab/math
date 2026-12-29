module

public import B0179.Machine.Output
public import B0179.Gate.Ratio

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open PPFormula Matrix RingExpr

universe u

variable {M : Machine} {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
  {v : Letter M.states M.counters → RM R n n} {δ : ℝ}

open TermSystem RankProfile

def penalty (k : ℕ) : ℝ := 19 * 11 * 64 * (106 + 2 * k)

theorem penalty_nonneg (k : ℕ) : 0 ≤ penalty k := by unfold penalty; positivity

theorem stepError_bounds (hδ : 0 ≤ δ) (k m : ℕ) :
    (2 * m + 40) * δ + k * ((m + 2) * δ) ≤ stepError k δ m ∧
    guardCost δ m ≤ stepError k δ m := by
  have h₁ : 0 ≤ 4 * (2 : ℝ) ^ m * (4 * m + 9) * δ := by positivity
  have h₂ : 0 ≤ (m : ℝ) * δ := by positivity
  have h₃ : 0 ≤ (k : ℝ) * ((m + 2) * δ) := by positivity
  unfold stepError guardCost
  constructor <;> linarith

variable (hk : 0 < M.counters) (hw : M.WellFormed) {α : ℝ} (ha : α ∈ Set.Icc (0 : ℝ) 1)
  (β : ℕ → ℝ) (hb : ∀ i, α ≤ 2 * β i) (hu : ∀ i, β i ≤ 1)
  (hc : ∀ i, ∃ T, M.Computes i T (β i))

include hk hw ha hb hu hc

theorem lower_bound (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ) :
    α * r.rank (v .inputStart) ≤ 2 * r.rank (v .outputZero) + penalty M.counters * δ := by
  let E (m : ℕ) := 11 * stepError M.counters δ m
  have hn (m : ℕ) := stepError_nonneg hδ M.counters m
  have hg (m : ℕ) := stepError_succ hδ M.counters m
  have h₁ (m : ℕ) := (stepError_bounds hδ M.counters m).1
  have h₂ (m : ℕ) := (stepError_bounds hδ M.counters m).2
  have h₃ (m : ℕ) : 0 ≤ (M.counters : ℝ) * ((m + 2) * δ) := by positivity
  have h₄ (m : ℕ) : 0 ≤ (m : ℝ) * δ := by positivity
  have h₅ : 3 * δ ≤ E 0 := by
    have H := h₁ 0
    push_cast at H
    unfold E
    linarith [hn 0, Nat.cast_nonneg (α := ℝ) M.counters,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) M.counters) hδ]
  rw [show penalty M.counters * δ = 19 * E 0 by
    simp only [penalty, E, stepError, guardCost, Nat.cast_zero, pow_zero]; ring]
  refine Discount.ratio_le (b := 32) (by norm_num) ha
    (fun m => (level hk v (v .inputRegion) m).dim r) (fun m => (stopped hk v m).dim r)
    (fun m => (level hk v (v .outputRegion) m).dim r) β
    (fun m => (stateLayer v 0 M.start (M.initial m)).dim r)
    (fun m => (stateLayer v 1 M.final (M.initial m)).dim r / 32) E ?_
    (fun _ => dim_nonneg _ _) (fun _ => dim_nonneg _ _) (fun m => mul_nonneg
      (by norm_num) (hn m)) ?_ ?_ ?_ hb ?_ ?_ ?_ ?_
  · refine ⟨Fintype.card (Fin n), ?_⟩
    rintro _ ⟨m, rfl⟩
    exact dim_le_card _ _
  · intro m
    unfold E
    linarith [hg m]
  · linarith [input_start_le hk hres]
  · linarith [output_zero_le hk hres]
  · intro m
    obtain ⟨T, hT⟩ := hc m
    exact computation_le hres hδ hw hT (hu m)
  · intro m
    unfold E
    linarith [input_le hk hres hδ m, h₁ m, h₃ m, hn m]
  · intro m
    unfold E
    linarith [entry_le hk hres hδ m, h₁ m, h₄ m, hn m]
  · intro m
    unfold E
    linarith [output_le hk hres hδ m, h₁ m, h₂ (m + 1), h₃ m, hn m, hg m]

theorem matrixBound : MatrixBound.{u} M.equations .inputStart .outputZero α
    (penalty M.counters) := by
  intro S _ s m x
  exact lower_bound hk hw ha β hb hu hc (M.residual_le_defect s x) (M.defect_nonneg s x)

end B0179.Machine

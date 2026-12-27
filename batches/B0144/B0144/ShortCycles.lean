module

public import B0144.CycleCertificateSmall
public import B0144.LowerBoundExamples

@[expose] public noncomputable section

namespace B0144

open Statements

variable {ℓ : ℕ} [NeZero ℓ]

theorem shift_of_cycleCondition_one {A B : ZMod ℓ → ZMod ℓ → ℝ} (h : CycleCondition 1 A B)
    {c : ℝ} (hc : 1 ≤ c) :
    2 * meanShiftCost A B ≤ c * (meanShiftCost A B + shiftCost A B 0 1) := by
  have hS := meanShiftCost_add_nonneg A B
  have := mul_le_mul_of_nonneg_right hc hS
  rcases h with h | ⟨ζ, h⟩ <;> linarith

theorem halfIntegralPairCost_eq_zero {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ τ : V ≃ W) (v v' : V)
    (h : ∀ w ∈ ({σ v, τ v} : Finset W), ∀ w' ∈ ({σ v', τ v'} : Finset W),
      (G.Adj v v' ↔ H.Adj w w')) :
    halfIntegralPairCost G H σ τ v v' = 0 := by
  have e : ∀ w ∈ ({σ v, τ v} : Finset W), ∀ w' ∈ ({σ v', τ v'} : Finset W),
      |G.adjMatrix ℝ v v' - H.adjMatrix ℝ w w'| = 0 := by
    intro w hw w' hw'
    have hi := h w hw w' hw'
    rw [abs_eq_zero, sub_eq_zero, SimpleGraph.adjMatrix_apply, SimpleGraph.adjMatrix_apply]
    by_cases hG : G.Adj v v'
    · rw [ite_eq_left hG, ite_eq_left (hi.mp hG)]
    · rw [ite_eq_right hG, ite_eq_right fun h' => hG (hi.mpr h')]
  unfold halfIntegralPairCost
  rw [e (σ v) (by simp) (σ v') (by simp), e (σ v) (by simp) (τ v') (by simp),
    e (τ v) (by simp) (σ v') (by simp), e (τ v) (by simp) (τ v') (by simp)]
  norm_num

theorem bound_of_separated (L : ℕ) (c : ℝ) (hc1 : 1 ≤ c) (hc2 : c ≤ 2)
    (hcyc : ∀ (ℓ : ℕ) [NeZero ℓ], 3 ≤ ℓ → ℓ ≤ L → ∀ A B : ZMod ℓ → ZMod ℓ → ℝ,
      IsAdjacencyMatrix A → IsAdjacencyMatrix B → SeparatedCycleCondition c A B) :
    IsBoundForSeparatedCycles L c := by
  intro V W _ _ _ G H _ _ σ τ hL hsep
  refine deltaEd_le_of_cycleBound G H σ τ c (fun ℓ => if ℓ ≤ 2 then 0 else c - 1) L hL
    (fun ℓ _ hℓ A B hA hB => ?_) (fun v v' hs h0 => ?_)
  · by_cases h2 : ℓ ≤ 2
    · simp only [ite_eq_left h2]
      have h1 : CycleCondition 1 A B := by
        have := NeZero.ne ℓ
        rcases (show ℓ = 1 ∨ ℓ = 2 by omega) with rfl | rfl
        · exact cycleCondition_one A B hA hB
        · exact cycleCondition_two A B hA hB
      exact cycleBound_of_shift le_rfl (shift_of_cycleCondition_one h1 hc1)
    · simp only [ite_eq_right h2]
      exact cycleBound_of_separatedCycleCondition hc1 hc2 (hcyc ℓ (by omega) hℓ A B hA hB)
  · by_cases h1 : Function.minimalPeriod (τ.trans σ.symm) v ≤ 2
    · simp only [ite_eq_left h1]
      split_ifs <;> linarith
    · by_cases h2 : Function.minimalPeriod (τ.trans σ.symm) v' ≤ 2
      · simp only [ite_eq_left h2]
        split_ifs; linarith
      · exact absurd (halfIntegralPairCost_eq_zero G H σ τ v v'
          (hsep v v' hs (by omega) (by omega))) h0

theorem separatedShortCycleConstants : SeparatedShortCycleConstants := by
  refine ⟨⟨?_, fun c hc => lower_three c hc⟩, ⟨?_, fun c hc => lower_four c hc⟩⟩
  · refine bound_of_separated 3 (6 / 5) (by norm_num) (by norm_num)
      (fun ℓ _ h3 hℓ A B hA hB => ?_)
    obtain rfl : ℓ = 3 := by omega
    exact separatedCycleCondition_three A B hA hB
  · refine bound_of_separated 4 (5 / 4) (by norm_num) (by norm_num)
      (fun ℓ _ h3 hℓ A B hA hB => ?_)
    rcases (show ℓ = 3 ∨ ℓ = 4 by omega) with rfl | rfl
    · exact (separatedCycleCondition_three A B hA hB).mono (by norm_num) (by norm_num)
    · exact separatedCycleCondition_four A B hA hB

end B0144

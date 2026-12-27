module

public import B0167.Subset.MatchingPlan
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {Ω : Type} [Fintype Ω] {Bk : NestedBlocks Ω} {s₀ c₀ : Ω → ℝ}

theorem matchedMass_nonneg (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) (h : ℕ) (ω : Ω) :
    0 ≤ matchedMass Bk s₀ c₀ h ω :=
  le_min (blockSum_nonneg (fun x => ((masses_nonneg (Bk := Bk) hs₀ hc₀) h x).1) ω)
    (blockSum_nonneg (fun x => ((masses_nonneg (Bk := Bk) hs₀ hc₀) h x).2) ω)

theorem matchingPlan_nonneg (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) (h : ℕ) (ω ω' : Ω) :
    0 ≤ matchingPlan Bk s₀ c₀ h ω ω' := by
  unfold matchingPlan
  have hm := masses_nonneg (Bk := Bk) hs₀ hc₀ h
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg (matchedMass_nonneg hs₀ hc₀ h ω) (hm ω).1)
      (hm ω').2) (mul_nonneg (blockSum_nonneg (fun x => (hm x).1) ω)
        (blockSum_nonneg (fun x => (hm x).2) ω))
  · exact le_rfl

theorem sum_matchingPlan_right (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) (h : ℕ) (ω : Ω) :
    ∑ ω', matchingPlan Bk s₀ c₀ h ω ω' =
      sourceMass Bk s₀ c₀ h ω - sourceMass Bk s₀ c₀ (h + 1) ω := by
  have hm := masses_nonneg (Bk := Bk) hs₀ hc₀ h
  set S := blockSum Bk h (sourceMass Bk s₀ c₀ h) ω with hS
  set C := blockSum Bk h (capacityMass Bk s₀ c₀ h) ω with hC
  set μ := matchedMass Bk s₀ c₀ h ω with hμ
  have e : ∀ ω', matchingPlan Bk s₀ c₀ h ω ω' = μ * sourceMass Bk s₀ c₀ h ω / (S * C) *
      (if Bk.rel h ω' ω then capacityMass Bk s₀ c₀ h ω' else 0) := fun ω' => by
    unfold matchingPlan
    by_cases h1 : Bk.rel h ω ω'
    · rw [ite_eq_left h1, ite_eq_left (Bk.symm h ω ω' h1)]
      ring
    · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (Bk.symm h ω' ω h2), mul_zero]
  rw [Finset.sum_congr rfl fun ω' _ => e ω', ← Finset.mul_sum, sourceMass_succ, ← hμ, ← hS]
  change μ * sourceMass Bk s₀ c₀ h ω / (S * C) * C = _
  have hS0 : 0 ≤ S := blockSum_nonneg (fun x => (hm x).1) ω
  have hC0 : 0 ≤ C := blockSum_nonneg (fun x => (hm x).2) ω
  rcases hS0.eq_or_lt with h0 | hSp
  · have : μ = 0 := by
      show min S C = 0
      rw [← h0]
      exact min_eq_left hC0
    rw [this]
    ring
  rcases hC0.eq_or_lt with h0 | hCp
  · have : μ = 0 := by
      show min S C = 0
      rw [← h0]
      exact min_eq_right hS0
    rw [this]
    ring
  field_simp
  ring

theorem sum_matchingPlan_left (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) (h : ℕ) (ω' : Ω) :
    ∑ ω, matchingPlan Bk s₀ c₀ h ω ω' =
      capacityMass Bk s₀ c₀ h ω' - capacityMass Bk s₀ c₀ (h + 1) ω' := by
  have hm := masses_nonneg (Bk := Bk) hs₀ hc₀ h
  set S := blockSum Bk h (sourceMass Bk s₀ c₀ h) ω' with hS
  set C := blockSum Bk h (capacityMass Bk s₀ c₀ h) ω' with hC
  set μ := matchedMass Bk s₀ c₀ h ω' with hμ
  have e : ∀ ω, matchingPlan Bk s₀ c₀ h ω ω' = μ * capacityMass Bk s₀ c₀ h ω' / (S * C) *
      (if Bk.rel h ω ω' then sourceMass Bk s₀ c₀ h ω else 0) := fun ω => by
    unfold matchingPlan
    by_cases h1 : Bk.rel h ω ω'
    · rw [ite_eq_left h1, ite_eq_left h1, hμ, hS, hC, matchedMass_congr h1, blockSum_congr _ h1,
        blockSum_congr (capacityMass Bk s₀ c₀ h) h1]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1, mul_zero]
  rw [Finset.sum_congr rfl fun ω _ => e ω, ← Finset.mul_sum, capacityMass_succ, ← hμ, ← hC]
  change μ * capacityMass Bk s₀ c₀ h ω' / (S * C) * S = _
  have hS0 : 0 ≤ S := blockSum_nonneg (fun x => (hm x).1) ω'
  have hC0 : 0 ≤ C := blockSum_nonneg (fun x => (hm x).2) ω'
  rcases hS0.eq_or_lt with h0 | hSp
  · have : μ = 0 := by
      show min S C = 0
      rw [← h0]
      exact min_eq_left hC0
    rw [this]
    ring
  rcases hC0.eq_or_lt with h0 | hCp
  · have : μ = 0 := by
      show min S C = 0
      rw [← h0]
      exact min_eq_right hS0
    rw [this]
    ring
  field_simp
  ring

theorem sourceMass_eq_zero_of_top (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) {H : ℕ}
    (htop : ∀ ω, blockSum Bk H (fun x => s₀ x - c₀ x) ω ≤ 0) (ω : Ω) :
    sourceMass Bk s₀ c₀ (H + 1) ω = 0 := by
  have hm := masses_nonneg (Bk := Bk) hs₀ hc₀ (H + 1)
  have h1 := blockSum_sourceMass_succ (Bk := Bk) hs₀ hc₀ H ω
  have h2 := blockSum_sub_invariant (Bk := Bk) hs₀ hc₀ H ω
  have h3 := htop ω
  have hμ : matchedMass Bk s₀ c₀ H ω = blockSum Bk H (sourceMass Bk s₀ c₀ H) ω := by
    unfold matchedMass
    exact min_eq_left (by linarith)
  rw [hμ, sub_self] at h1
  have h4 := le_blockSum (Bk := Bk) (h := H) (fun x => (hm x).1) ω
  linarith [(hm ω).1]

theorem sum_Ico_sub_succ (a : ℕ → ℝ) {m N : ℕ} (hmN : m ≤ N) :
    ∑ h ∈ Ico m N, (a h - a (h + 1)) = a m - a N := by
  rw [Finset.sum_Ico_eq_sum_range]
  have := Finset.sum_range_sub' (fun k => a (m + k)) (N - m)
  rw [show m + (N - m) = N by omega, add_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_assoc]

theorem sum_matchingPlan_cost_le (hs₀ : ∀ ω, 0 ≤ s₀ ω) (hc₀ : ∀ ω, 0 ≤ c₀ ω) (H : ℕ)
    (κ : Ω → Ω → ℝ) (f : ℕ → Ω → ℝ) (hf : ∀ i ω, 0 ≤ f i ω)
    (hκ : ∀ h ≤ H, ∀ ω ω', Bk.rel h ω ω' → κ ω ω' ≤ ∑ i ∈ range h, (f i ω + f i ω')) :
    ∑ h ∈ range (H + 1), ∑ ω, ∑ ω', matchingPlan Bk s₀ c₀ h ω ω' * κ ω ω' ≤
      ∑ i ∈ range H, (∑ ω, f i ω * sourceMass Bk s₀ c₀ (i + 1) ω +
        ∑ ω', f i ω' * (capacityMass Bk s₀ c₀ (i + 1) ω' - capacityMass Bk s₀ c₀ (H + 1) ω')) := by
  have hstep : ∀ h ≤ H, ∑ ω, ∑ ω', matchingPlan Bk s₀ c₀ h ω ω' * κ ω ω' ≤
      ∑ i ∈ range h, (∑ ω, f i ω * (sourceMass Bk s₀ c₀ h ω - sourceMass Bk s₀ c₀ (h + 1) ω) +
        ∑ ω', f i ω' * (capacityMass Bk s₀ c₀ h ω' - capacityMass Bk s₀ c₀ (h + 1) ω')) := by
    intro h hH
    calc ∑ ω, ∑ ω', matchingPlan Bk s₀ c₀ h ω ω' * κ ω ω'
        ≤ ∑ ω, ∑ ω', matchingPlan Bk s₀ c₀ h ω ω' * ∑ i ∈ range h, (f i ω + f i ω') := by
          refine Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ => ?_
          by_cases h1 : Bk.rel h ω ω'
          · exact mul_le_mul_of_nonneg_left (hκ h hH ω ω' h1) (matchingPlan_nonneg hs₀ hc₀ h ω ω')
          · have : matchingPlan Bk s₀ c₀ h ω ω' = 0 := by
              unfold matchingPlan
              rw [ite_eq_right h1]
            rw [this, zero_mul, zero_mul]
      _ = ∑ i ∈ range h, (∑ ω, f i ω * ∑ ω', matchingPlan Bk s₀ c₀ h ω ω' +
            ∑ ω', f i ω' * ∑ ω, matchingPlan Bk s₀ c₀ h ω ω') := by
          have e1 : ∀ ω ω', matchingPlan Bk s₀ c₀ h ω ω' * ∑ i ∈ range h, (f i ω + f i ω') =
              ∑ i ∈ range h, (f i ω * matchingPlan Bk s₀ c₀ h ω ω' +
                f i ω' * matchingPlan Bk s₀ c₀ h ω ω') := fun ω ω' => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => e1 ω ω']
          rw [Finset.sum_congr rfl fun ω _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl fun ω _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ω' _ => (Finset.mul_sum _ _ _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          · exact Finset.sum_congr rfl fun ω _ => by rw [sum_matchingPlan_right hs₀ hc₀]
          · exact Finset.sum_congr rfl fun ω' _ => by rw [sum_matchingPlan_left hs₀ hc₀]
  refine (Finset.sum_le_sum fun h hh => hstep h (by have := Finset.mem_range.1 hh; omega)).trans ?_
  rw [Finset.sum_comm' (t' := range H) (s' := fun i => Ico (i + 1) (H + 1))
    (fun h i => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiH : i + 1 ≤ H + 1 := by
    have := Finset.mem_range.1 hi
    omega
  rw [Finset.sum_add_distrib]
  have hs : ∑ h ∈ Ico (i + 1) (H + 1), ∑ ω, f i ω *
      (sourceMass Bk s₀ c₀ h ω - sourceMass Bk s₀ c₀ (h + 1) ω) =
      ∑ ω, f i ω * (sourceMass Bk s₀ c₀ (i + 1) ω - sourceMass Bk s₀ c₀ (H + 1) ω) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← Finset.mul_sum, sum_Ico_sub_succ (fun h => sourceMass Bk s₀ c₀ h ω) hiH]
  have hc : ∑ h ∈ Ico (i + 1) (H + 1), ∑ ω', f i ω' *
      (capacityMass Bk s₀ c₀ h ω' - capacityMass Bk s₀ c₀ (h + 1) ω') =
      ∑ ω', f i ω' * (capacityMass Bk s₀ c₀ (i + 1) ω' - capacityMass Bk s₀ c₀ (H + 1) ω') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [← Finset.mul_sum, sum_Ico_sub_succ (fun h => capacityMass Bk s₀ c₀ h ω') hiH]
  rw [hs, hc]
  have hle : ∑ ω, f i ω * (sourceMass Bk s₀ c₀ (i + 1) ω - sourceMass Bk s₀ c₀ (H + 1) ω) ≤
      ∑ ω, f i ω * sourceMass Bk s₀ c₀ (i + 1) ω :=
    Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
      (by linarith [((masses_nonneg (Bk := Bk) hs₀ hc₀) (H + 1) ω).1]) (hf i ω)
  linarith

end

end B0167

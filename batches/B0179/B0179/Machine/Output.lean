module

public import B0179.Machine.Input

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open PPFormula Matrix RingExpr

universe u

variable {M : Machine} (hk : 0 < M.counters) {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
  {v : Letter M.states M.counters → RM R n n} {δ : ℝ}

theorem fixed_le_rank (r : SylvesterRank R) (V : PPFormula R (Fin n)) (B : RM R n n)
    (h : V.Implies (ker (1 - B))) : V.dim r ≤ r.rank B := by
  rw [← imageDim_one]
  refine imageDim_le_of_eq r V fun S _ _ x hx => ?_
  have hb := h S hx
  rwa [mem_ker_sol, sub_smulVec, sub_eq_zero] at hb

variable (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ)

include hres hδ

omit hδ in
theorem output_zero_le :
    (level hk v (v .outputRegion) 0).dim r ≤ r.rank (v .outputZero) + 3 * δ := by
  let V := level hk v (v .outputRegion) 0
  have hs := hres .outputSplit
  have ht := hres .outputPositiveTest
  have hu := hres (.outputCommute 1)
  have hy := hres (.outputCounterCommute 1)
  simp only [residual, system, hk, ↓reduceDIte, one_ne_zero, ↓reduceIte, commute,
    eval, eval_sub] at hs ht hu hy
  rw [SylvesterRank.rank_sub_comm r] at hs ht hu hy
  have h := dim_le_branch r V (v .outputRegion) (v .outputZero) (v .outputPositive)
    (layer_implies_region _ _ _ _)
  rw [sub_sub] at h
  have h₁ := imageDim_inequality_guard r V (v .generator) (v (.counter ⟨0, hk⟩))
    (v .outputPositive) 0 (level_counter hk _ _) hu hy (v .outputTest) (by rwa [pow_zero])
  have h₂ := fixed_le_rank r (V.inf (ker (1 - v .outputZero))) (v .outputZero)
    (inf_implies_right _ _)
  push_cast at h₁
  linarith

variable (v) in
def positive (m : ℕ) :=
  (level hk v (v .outputRegion) (m + 1)).inf (ker (1 - v .outputPositive))

theorem output_positive_le (m : ℕ) :
    (level hk v (v .outputRegion) (m + 1)).dim r ≤
      (positive hk v m).dim r + guardCost δ (m + 1) := by
  let V := level hk v (v .outputRegion) (m + 1)
  have hs := hres .outputSplit
  have ht := hres .outputZeroTest
  have hu := hres (.outputCommute 0)
  have hy := hres (.outputCounterCommute 0)
  simp only [residual, system, hk, ↓reduceDIte, ↓reduceIte, commute, eval] at hs ht hu hy
  rw [SylvesterRank.rank_sub_comm r] at hs ht hu hy
  have h := dim_le_branch r V (v .outputRegion) (v .outputPositive) (v .outputZero)
    (layer_implies_region _ _ _ _)
  rw [sub_sub, add_comm (v .outputPositive)] at h
  have h₁ := imageDim_equality_guard r V (v .generator) (v (.counter ⟨0, hk⟩))
    (v .outputZero) (m + 1) (level_counter hk _ _) hu hy 0
    (by rwa [pow_zero, Matrix.sub_mul, Matrix.one_mul])
  rw [pow_zero] at h₁
  have h₂ := dim_ker_generator hres (m + 1) (by omega) hδ
  unfold positive guardCost
  linarith

theorem merge_le (m : ℕ) :
    (positive hk v m).dim r + (stateLayer v 1 M.final (M.initial m)).dim r ≤
      (level hk v (v .merge) m).dim r + 2 * (5 * δ + (m + 3) * δ) := by
  let V (s : Fin 2) := if s = 0 then positive hk v m else stateLayer v 1 M.final (M.initial m)
  let B (s : Fin 2) := if s = 0 then v .outputPositive else v (.region 1 M.final)
  let J (s : Fin 2) := v (.mergeMap s)
  let L (s : Fin 2) := v (.mergeRetraction s)
  have h := sum_dim_le_layer r V B J L (v .merge) (v .generator)
    (fun _ : Fin 1 => v (.counter ⟨0, hk⟩)) (fun _ => m) (ε := (m + 3) * δ) hδ
  rw [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat,
    one_mul, show (2 : ℝ) + 3 = 5 by norm_num] at h
  have h₀ : V 0 = positive hk v m := by simp [V]
  have h₁ : V 1 = stateLayer v 1 M.final (M.initial m) := by simp [V]
  rw [h₀, h₁] at h
  apply h
  · intro s
    unfold V B
    split
    · exact inf_implies_right _ _
    · exact layer_implies_region _ _ _ _
  · intro s
    have H := hres (.mergeSupport s)
    rw [SylvesterRank.rank_sub_comm r]
    by_cases h' : s = 0 <;> simpa only [residual, system, h', ↓reduceIte, eval, J, B] using H
  · intro s
    have H := hres (.mergeRetraction s s)
    by_cases h' : s = 0 <;> simpa only [residual, system, h', ↓reduceIte, eval, J, L, B] using H
  · intro s s' hne
    have H := hres (.mergeRetraction s s')
    simp only [residual, system, hne, ↓reduceIte, eval, zero_sub, r.rank_neg] at H
    exact H
  · intro s _
    have H := hres (.mergeShift s)
    have G := hres (.mergeCommute s)
    simp only [residual, system, hk, ↓reduceDIte, eval, commute] at H G
    rw [SylvesterRank.rank_sub_comm r] at H G
    by_cases hs : s = 0
    · rw [show (if s = 0 then var Letter.inverse else one : M.Word) =
        var Letter.inverse by simp [hs], eval] at H
      have hY := implies_trans (inf_implies_left _ (ker (1 - v .outputPositive)))
        (level_counter hk (v := v) (v .outputRegion) (m + 1))
      have ht := imageDim_unshift_le r (positive hk v m) (v .generator) (v (.counter ⟨0, hk⟩))
        (J s) (m + 1) hY (v .inverse) m rfl
      have hi := hres .inverseLeft
      simp only [residual, system, eval] at hi
      rw [show V s = positive hk v m by simp [V, hs]]
      unfold J at ht ⊢
      nlinarith
    · simp only [hs, ↓reduceIte, eval, Matrix.mul_one] at H
      have hY : (V s).Implies (ker (v (.counter ⟨0, hk⟩) - v .generator ^ m)) := by
        rw [show V s = stateLayer v 1 M.final (M.initial m) by simp [V, hs]]
        exact layer_implies_counter _ _ (fun j => v (.counter j)) (M.initial m) ⟨0, hk⟩
      have ht := imageDim_copy_le r (V s) (v .generator) (v (.counter ⟨0, hk⟩)) (J s) m hY
      unfold J at ht ⊢
      nlinarith

theorem output_le (m : ℕ) :
    (level hk v (v .outputRegion) (m + 1)).dim r / 32 +
      (stateLayer v 1 M.final (M.initial m)).dim r / 32 ≤
        (level hk v (v .outputRegion) m).dim r +
          (guardCost δ (m + 1) + (2 * m + 6) * δ) := by
  let V := level hk v (v .merge) m
  have hc := hres .outputCover
  simp only [residual, system, eval, eval_sumFin] at hc
  rw [SylvesterRank.rank_sub_comm r] at hc
  have hs (s : Fin 32) :
      r.rank (v (.outputMap s) - v .outputRegion * v (.outputMap s) * v .merge) ≤ δ := by
    have H := hres (.outputSupport s)
    simp only [residual, system, eval] at H
    rwa [SylvesterRank.rank_sub_comm r]
  have ht (s : Fin 32) :
      imageDim r V ((v (.counter ⟨0, hk⟩) - v .generator ^ m) * v (.outputMap s)) ≤
        (m + 1) * δ := by
    have hu := hres (.outputMapCommute s)
    have hy := hres (.outputMapCounter s)
    simp only [residual, system, hk, ↓reduceDIte, commute, eval] at hu hy
    rw [SylvesterRank.rank_sub_comm r] at hu hy
    exact imageDim_projection_le r V _ _ _ m (level_counter hk _ m) hu hy
  have H := dim_le_layer_copies r V (v .merge) (fun s => v (.outputMap s))
    (fun s => v (.outputRetraction s)) (v .outputRegion) (v .generator)
    (fun _ : Fin 1 => v (.counter ⟨0, hk⟩)) (fun _ => m)
    (layer_implies_region _ _ _ _) hc hs (fun s _ => ht s)
  rw [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, one_mul] at H
  have h₁ := output_positive_le hk hres hδ m
  have h₂ := merge_le hk hres hδ m
  have h₃ : 0 ≤ guardCost δ (m + 1) := by unfold guardCost; positivity
  have h₄ : 0 ≤ (m : ℝ) * δ := by positivity
  dsimp only [V, level] at H h₁ h₂ ⊢
  linarith

end B0179.Machine

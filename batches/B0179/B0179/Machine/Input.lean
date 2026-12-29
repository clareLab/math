module

public import B0179.Machine.Run

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open PPFormula Matrix RingExpr

universe u

variable {M : Machine} (hk : 0 < M.counters) {R : Type u} [Ring R] {r : SylvesterRank R} {n : ℕ}
  {v : Letter M.states M.counters → RM R n n} {δ : ℝ}

variable (v) in
def level (A : RM R n n) (m : ℕ) : PPFormula R (Fin n) :=
  layer A (v .generator) (fun _ : Fin 1 => v (.counter ⟨0, hk⟩)) (fun _ => m)

variable (v) in
def stopped (m : ℕ) : PPFormula R (Fin n) :=
  (level hk v (v .inputRegion) m).inf (ker (1 - v .inputStop))

theorem level_counter (A : RM R n n) (m : ℕ) :
    (level hk v A m).Implies (ker (v (.counter ⟨0, hk⟩) - v .generator ^ m)) :=
  layer_implies_counter _ _ (fun _ : Fin 1 => v (.counter ⟨0, hk⟩)) (fun _ => m) 0

variable (hres : ∀ e, M.residual r v e ≤ δ) (hδ : 0 ≤ δ)

include hres hδ

omit hδ in
theorem input_start_le :
    r.rank (v .inputStart) ≤ (level hk v (v .inputRegion) 0).dim r + 2 * δ := by
  let V := (PPFormula.top (Fin n) : PPFormula R (Fin n))
  have h := imageDim_le_layer r V (v .inputStart) (v .inputRegion) (v .generator)
    (fun _ : Fin 1 => v (.counter ⟨0, hk⟩)) (fun _ => 0)
  have he : imageDim r V (v .inputStart) = r.rank (v .inputStart) := by
    rw [imageDim, dim_map_top, r.rankOn_fin]
  rw [he, Fin.sum_univ_one] at h
  have hs := hres .inputStartSub
  have hz := hres .inputStartZero
  simp only [residual, system, hk, ↓reduceDIte, eval] at hs hz
  have h₁ := imageDim_le_rank r V ((1 - v .inputRegion) * v .inputStart)
  rw [Matrix.sub_mul, Matrix.one_mul, SylvesterRank.rank_sub_comm r] at h₁
  rw [Matrix.sub_mul, Matrix.one_mul] at h
  rw [SylvesterRank.rank_sub_comm r] at hz
  have h₂ := imageDim_init_le r V (v .generator) (v (.counter ⟨0, hk⟩)) (v .inputStart)
  unfold level
  linarith

theorem input_continue_le (m : ℕ) :
    32 * (level hk v (v .inputContinue) m).dim r ≤
      (level hk v (v .inputRegion) (m + 1)).dim r + 32 * (35 * δ + (m + 2) * δ) := by
  let V := level hk v (v .inputContinue) m
  have h := sum_dim_le_layer r (fun _ : Fin 32 => V) (fun _ => v .inputContinue)
    (fun s => v (.inputStep s)) (fun s => v (.inputStepRetraction s)) (v .inputRegion)
    (v .generator) (fun _ : Fin 1 => v (.counter ⟨0, hk⟩)) (fun _ => m + 1)
    (ε := (m + 2) * δ) hδ (fun _ => layer_implies_region _ _ _ _)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Nat.cast_ofNat, Nat.cast_one, one_mul, show (32 : ℝ) + 3 = 35 by norm_num] at h
  apply h
  · intro s
    have H := hres (.inputStepSupport s)
    simp only [residual, system, eval] at H
    rwa [SylvesterRank.rank_sub_comm r]
  · intro s
    have H := hres (.inputStepRetraction s s)
    simp only [residual, system, ↓reduceIte, eval] at H
    exact H
  · intro s s' hne
    have H := hres (.inputStepRetraction s s')
    simp only [residual, system, hne, ↓reduceIte, eval, zero_sub, r.rank_neg] at H
    exact H
  · intro s _
    have H := hres (.inputStepShift s)
    have G := hres (.inputStepCommute s)
    simp only [residual, system, hk, ↓reduceDIte, commute, eval] at H G
    rw [SylvesterRank.rank_sub_comm r] at H G
    exact imageDim_transport_le hres hδ V _ _ Shift.up m (level_counter hk _ m) H G
      (by simp)

theorem input_le (m : ℕ) :
    (level hk v (v .inputRegion) m).dim r ≤ (stopped hk v m).dim r +
      (level hk v (v .inputRegion) (m + 1)).dim r / 32 + (2 * m + 40) * δ := by
  let V := level hk v (v .inputRegion) m
  let C := v .inputContinue
  have hs := hres .inputSplit
  have hi := hres (.inputIdempotent 0)
  have hu := hres (.inputCommute 0)
  have hy := hres (.inputCounterCommute 0)
  simp only [residual, system, hk, ↓reduceDIte, ↓reduceIte, commute, eval] at hs hi hu hy
  rw [SylvesterRank.rank_sub_comm r] at hs hu hy
  have h := dim_le_branch r V (v .inputRegion) (v .inputStop) C (layer_implies_region _ _ _ _)
  rw [sub_sub, add_comm (v .inputStop)] at h
  have h₁ := imageDim_le_layer r V C C (v .generator)
    (fun _ : Fin 1 => v (.counter ⟨0, hk⟩)) (fun _ => m)
  rw [Fin.sum_univ_one] at h₁
  have h₂ := imageDim_le_rank r V ((1 - C) * C)
  rw [Matrix.sub_mul, Matrix.one_mul] at h₁ h₂
  have h₃ := imageDim_projection_le r V (v .generator) (v (.counter ⟨0, hk⟩)) C m
    (level_counter hk _ m) hu hy
  have h₄ := input_continue_le hk hres hδ m
  dsimp only [stopped, level, V, C] at h h₁ h₂ h₃ h₄ ⊢
  linarith

theorem entry_le (m : ℕ) :
    (stopped hk v m).dim r ≤ (stateLayer v 0 M.start (M.initial m)).dim r +
      4 * δ + M.counters * ((m + 2) * δ) := by
  let V := stopped hk v m
  have h := sum_dim_le_layer r (fun _ : Fin 1 => V) (fun _ => v .inputStop)
    (fun _ => v .entry) (fun _ => v .entryRetraction) (v (.region 0 M.start))
    (v .generator) (fun j => v (.counter j)) (M.initial m) (ε := (m + 2) * δ) hδ
    (fun _ => inf_implies_right _ _)
  rw [add_assoc]
  simp only [Fin.sum_univ_one, Fintype.card_fin, Nat.cast_one, one_mul,
    show (1 : ℝ) + 3 = 4 by norm_num] at h
  apply h
  · intro _
    have H := hres .entrySupport
    simp only [residual, system, eval] at H
    rwa [SylvesterRank.rank_sub_comm r]
  · intro _
    have H := hres .entryRetraction
    simp only [residual, system, eval] at H
    exact H
  · exact fun s s' hne => (hne (Subsingleton.elim s s')).elim
  · intro _ j
    have H := hres (.entryCounter j)
    by_cases hj : j.val = 0
    · have hje : j = ⟨0, hk⟩ := Fin.ext hj
      subst j
      have G := hres .entryCommute
      simp only [residual, system, ↓reduceIte, eval, commute] at H G
      rw [SylvesterRank.rank_sub_comm r] at H G
      have hc := imageDim_copy_le r V (v .generator) (v (.counter ⟨0, hk⟩)) (v .entry) m
        (implies_trans (inf_implies_left _ _) (level_counter hk _ m))
      simp only [initial, ↓reduceIte]
      nlinarith
    · simp only [residual, system, hj, ↓reduceIte, eval] at H
      rw [SylvesterRank.rank_sub_comm r] at H
      simp only [initial, hj, ↓reduceIte]
      have hc := imageDim_init_le r V (v .generator) (v (.counter j)) (v .entry)
      nlinarith

end B0179.Machine

module

public import B0167.Subset.ChainFacts
public import B0167.Subset.MatchingCost
public import B0167.Subset.Radius

@[expose] public section

namespace B0167

open Finset Matrix

noncomputable section

variable {n : ℕ}

def chainBlocks (n J : ℕ) : NestedBlocks (Fin (J + 1) → Fin n) where
  rel h ω ω' := BlockEq h ω ω'
  dec h ω ω' := inferInstance
  refl _ _ := fun _ _ => rfl
  symm _ _ _ h i hi := (h i hi).symm
  trans _ _ _ _ h1 h2 i hi := (h1 i hi).trans (h2 i hi)
  mono _ _ _ h i hi := h i (by omega)

theorem chainLaw_nonneg : ∀ (J : ℕ) (T : ℕ → Matrix (Fin n) (Fin n) ℝ),
    IsStochasticFrom T J → ∀ ω, 0 ≤ chainLaw J T ω := by
  intro J
  induction J with
  | zero => intro T _ ω; exact inv_nonneg.2 (Nat.cast_nonneg n)
  | succ J ih =>
    intro T hT ω
    exact mul_nonneg ((hT 1 le_rfl (by omega)).1 _ _)
      (ih (shiftKernels T) (isStochasticFrom_shift hT) _)

theorem inv_sq_sum_le : ∀ h : ℕ, 1 ≤ h →
    ∑ i ∈ range h, 1 / ((i : ℝ) + 1) ^ 2 ≤ 5 / 3 - 1 / ((h : ℝ) + 1 / 2) := by
  intro h hh
  induction h with
  | zero => omega
  | succ h ih =>
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0
      norm_num
    · rw [Finset.sum_range_succ]
      have := ih hpos
      have hh0 : (0 : ℝ) < h := by exact_mod_cast hpos
      have key : 1 / ((h : ℝ) + 1) ^ 2 ≤
          1 / ((h : ℝ) + 1 / 2) - 1 / (((h + 1 : ℕ) : ℝ) + 1 / 2) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast at key ⊢
      linarith

theorem sq_sum_le_inv_sq {h : ℕ} (c : ℕ → ℝ) :
    (∑ i ∈ range h, c i) ^ 2 ≤ 5 / 3 * ∑ i ∈ range h, ((i : ℝ) + 1) ^ 2 * c i ^ 2 := by
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (range h) (fun i => 1 / ((i : ℝ) + 1))
    (fun i => ((i : ℝ) + 1) * c i)
  have e : ∀ i ∈ range h, 1 / ((i : ℝ) + 1) * (((i : ℝ) + 1) * c i) = c i := fun i _ => by
    field_simp
  rw [Finset.sum_congr rfl e] at hcs
  have h1 := inv_sq_sum_le h hpos
  have h2 : ∑ i ∈ range h, (1 / ((i : ℝ) + 1)) ^ 2 ≤ 5 / 3 := by
    have : ∀ i ∈ range h, (1 / ((i : ℝ) + 1)) ^ 2 = 1 / ((i : ℝ) + 1) ^ 2 := fun i _ => by
      rw [div_pow, one_pow]
    rw [Finset.sum_congr rfl this]
    have : (0 : ℝ) ≤ 1 / ((h : ℝ) + 1 / 2) := by positivity
    linarith
  have h3 : ∑ i ∈ range h, (((i : ℝ) + 1) * c i) ^ 2 =
      ∑ i ∈ range h, ((i : ℝ) + 1) ^ 2 * c i ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h3] at hcs
  have h4 : 0 ≤ ∑ i ∈ range h, ((i : ℝ) + 1) ^ 2 * c i ^ 2 :=
    Finset.sum_nonneg fun i _ => by positivity
  nlinarith

def stepDist (v : Fin n → Pt n) (J i : ℕ) (ω : Fin (J + 1) → Fin n) : ℝ :=
  if hi : i + 1 ≤ J then ‖v (ω ⟨i, by omega⟩) - v (ω ⟨i + 1, by omega⟩)‖ else 0

theorem stepDist_nonneg (v : Fin n → Pt n) (J i : ℕ) (ω : Fin (J + 1) → Fin n) :
    0 ≤ stepDist v J i ω := by
  unfold stepDist
  split_ifs
  · exact norm_nonneg _
  · exact le_rfl

theorem norm_sub_le_sum_stepDist (v : Fin n → Pt n) {J : ℕ} (ω : Fin (J + 1) → Fin n) :
    ∀ h (hh : h ≤ J), ‖v (ω 0) - v (ω ⟨h, by omega⟩)‖ ≤ ∑ i ∈ range h, stepDist v J i ω := by
  intro h
  induction h with
  | zero => intro _; simp
  | succ h ih =>
    intro hh
    rw [Finset.sum_range_succ]
    have h1 := ih (by omega)
    have h2 : stepDist v J h ω = ‖v (ω ⟨h, by omega⟩) - v (ω ⟨h + 1, by omega⟩)‖ := by
      unfold stepDist
      rw [dite_eq_left hh]
    rw [h2]
    calc ‖v (ω 0) - v (ω ⟨h + 1, by omega⟩)‖
        ≤ ‖v (ω 0) - v (ω ⟨h, by omega⟩)‖ + ‖v (ω ⟨h, by omega⟩) - v (ω ⟨h + 1, by omega⟩)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith

def stepCost (v : Fin n → Pt n) (J i : ℕ) (ω : Fin (J + 1) → Fin n) : ℝ :=
  10 / 3 * ((i : ℝ) + 1) ^ 2 * stepDist v J i ω ^ 2

theorem stepCost_nonneg (v : Fin n → Pt n) (J i : ℕ) (ω : Fin (J + 1) → Fin n) :
    0 ≤ stepCost v J i ω := by
  unfold stepCost
  positivity

theorem sq_norm_sub_le_stepCost (v : Fin n → Pt n) {J h : ℕ} (hh : h ≤ J)
    {ω ω' : Fin (J + 1) → Fin n} (hωω' : BlockEq h ω ω') :
    ‖v (ω 0) - v (ω' 0)‖ ^ 2 ≤ ∑ i ∈ range h, (stepCost v J i ω + stepCost v J i ω') := by
  have heq : ω ⟨h, by omega⟩ = ω' ⟨h, by omega⟩ := hωω' ⟨h, by omega⟩ le_rfl
  have h1 := norm_sub_le_sum_stepDist v ω h hh
  have h2 := norm_sub_le_sum_stepDist v ω' h hh
  have h3 : ‖v (ω 0) - v (ω' 0)‖ ≤ ∑ i ∈ range h, (stepDist v J i ω + stepDist v J i ω') := by
    calc ‖v (ω 0) - v (ω' 0)‖ ≤ ‖v (ω 0) - v (ω ⟨h, by omega⟩)‖ +
          ‖v (ω ⟨h, by omega⟩) - v (ω' 0)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖v (ω 0) - v (ω ⟨h, by omega⟩)‖ + ‖v (ω' 0) - v (ω' ⟨h, by omega⟩)‖ := by
          rw [heq, norm_sub_rev (v (ω' ⟨h, by omega⟩))]
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  have h4 := sq_sum_le_inv_sq (h := h) (fun i => stepDist v J i ω + stepDist v J i ω')
  have h5 : ‖v (ω 0) - v (ω' 0)‖ ^ 2 ≤
      (∑ i ∈ range h, (stepDist v J i ω + stepDist v J i ω')) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  refine h5.trans (h4.trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold stepCost
  have := stepDist_nonneg v J i ω
  have := stepDist_nonneg v J i ω'
  have := mul_nonneg (sq_nonneg ((i : ℝ) + 1)) (sq_nonneg (stepDist v J i ω - stepDist v J i ω'))
  nlinarith

end

end B0167

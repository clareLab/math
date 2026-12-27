module

public import B0167.Subset.Padding

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n : ℕ} {v : Fin n → Pt n}

def centreBall (v : Fin n → Pt n) (K : ℕ) (β : ℝ) (y : Fin n) : Finset (Fin n) :=
  univ.filter fun z => 0 < radius v K y ∧ ‖v y - v z‖ < β * radius v K y

def cell (v : Fin n → Pt n) (K : ℕ) (β : ℝ) (ρ : Equiv.Perm (Fin n)) (y : Fin n) :
    Finset (Fin n) :=
  univ.filter fun z => IsFirst ρ (univ.filter fun y' => z ∈ centreBall v K β y') y

def cellDist (v : Fin n → Pt n) (U : Finset (Fin n)) (z : Fin n) : ℝ :=
  if h : (univ \ U).Nonempty then (univ \ U).inf' h (fun w => ‖v z - v w‖) else 0

theorem eq_of_mem_cell {K : ℕ} {β : ℝ} {ρ : Equiv.Perm (Fin n)} {y y' z : Fin n}
    (h : z ∈ cell v K β ρ y) (h' : z ∈ cell v K β ρ y') : y = y' :=
  isFirst_unique (mem_filter.1 h).2 (mem_filter.1 h').2

theorem mem_centreBall_of_mem_cell {K : ℕ} {β : ℝ} {ρ : Equiv.Perm (Fin n)} {y z : Fin n}
    (h : z ∈ cell v K β ρ y) : z ∈ centreBall v K β y :=
  (mem_filter.1 (mem_filter.1 h).2.1).2

theorem card_cell_le {K : ℕ} (hK1 : 1 ≤ K) {β : ℝ} (hβ : β ≤ 1) (ρ : Equiv.Perm (Fin n))
    (y : Fin n) : (cell v K β ρ y).card ≤ K - 1 := by
  refine le_trans (Finset.card_le_card fun z hz => ?_) (card_lt_radius_le (v := v) hK1 y)
  have h := mem_filter.1 (mem_centreBall_of_mem_cell hz)
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have := h.2.1
  nlinarith [h.2.2]

theorem cellDist_nonneg (U : Finset (Fin n)) (z : Fin n) : 0 ≤ cellDist v U z := by
  unfold cellDist
  split_ifs with h
  · exact (Finset.le_inf'_iff h _).2 fun w _ => norm_nonneg _
  · exact le_rfl

theorem cellDist_le {U : Finset (Fin n)} {z w : Fin n} (hw : w ∉ U) :
    cellDist v U z ≤ ‖v z - v w‖ := by
  have hm : w ∈ univ \ U := mem_sdiff.2 ⟨mem_univ _, hw⟩
  unfold cellDist
  rw [dite_eq_left ⟨w, hm⟩]
  exact Finset.inf'_le _ hm

theorem cellDist_eq_zero {U : Finset (Fin n)} {z : Fin n} (hz : z ∉ U) : cellDist v U z = 0 :=
  le_antisymm ((cellDist_le hz).trans (by simp)) (cellDist_nonneg U z)

theorem cellDist_sub_le (U : Finset (Fin n)) (z z' : Fin n) :
    cellDist v U z - cellDist v U z' ≤ ‖v z - v z'‖ := by
  unfold cellDist
  split_ifs with h
  · obtain ⟨w, hw, e⟩ := Finset.exists_mem_eq_inf' h (fun w => ‖v z' - v w‖)
    rw [e]
    have h1 : (univ \ U).inf' h (fun w => ‖v z - v w‖) ≤ ‖v z - v w‖ := Finset.inf'_le _ hw
    have h2 : ‖v z - v w‖ ≤ ‖v z - v z'‖ + ‖v z' - v w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  · simp

theorem abs_cellDist_sub_le (U : Finset (Fin n)) (z z' : Fin n) :
    |cellDist v U z - cellDist v U z'| ≤ ‖v z - v z'‖ := by
  rw [abs_le]
  constructor
  · have := cellDist_sub_le (v := v) U z' z
    rw [norm_sub_rev] at this
    linarith
  · exact cellDist_sub_le U z z'

theorem sum_cellDist_le {K : ℕ} {β : ℝ} {ρ : Equiv.Perm (Fin n)} {z : Fin n} {D : ℝ}
    (h : ∀ y, z ∈ cell v K β ρ y → cellDist v (cell v K β ρ y) z ≤ D) (hD : 0 ≤ D) :
    ∑ y, cellDist v (cell v K β ρ y) z ≤ D := by
  by_cases hz : ∃ y, z ∈ cell v K β ρ y
  · obtain ⟨y, hy⟩ := hz
    rw [Finset.sum_eq_single y]
    · exact h y hy
    · intro y' _ hy'
      exact cellDist_eq_zero fun h' => hy' (eq_of_mem_cell hy h').symm
    · intro h'
      exact absurd (mem_univ y) h'
  · push Not at hz
    rw [Finset.sum_eq_zero fun y _ => cellDist_eq_zero (hz y)]
    exact hD

theorem sum_sq_cellDist_sub_le (K : ℕ) (β : ℝ) (ρ : Equiv.Perm (Fin n)) (z z' : Fin n) :
    ∑ y, (cellDist v (cell v K β ρ y) z - cellDist v (cell v K β ρ y) z') ^ 2 ≤
      2 * ‖v z - v z'‖ ^ 2 := by
  set D := ‖v z - v z'‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  by_cases hsame : ∃ y, z ∈ cell v K β ρ y ∧ z' ∈ cell v K β ρ y
  · obtain ⟨y, hy, hy'⟩ := hsame
    rw [Finset.sum_eq_single y]
    · have h := abs_cellDist_sub_le (v := v) (cell v K β ρ y) z z'
      have h2 : (cellDist v (cell v K β ρ y) z - cellDist v (cell v K β ρ y) z') ^ 2 ≤ D ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      nlinarith [sq_nonneg D]
    · intro y'' _ hy''
      rw [cellDist_eq_zero fun h' => hy'' (eq_of_mem_cell hy h').symm,
        cellDist_eq_zero fun h' => hy'' (eq_of_mem_cell hy' h').symm]
      ring
    · intro h'
      exact absurd (mem_univ y) h'
  push Not at hsame
  have hz : ∀ y, z ∈ cell v K β ρ y → cellDist v (cell v K β ρ y) z ≤ D := fun y hy =>
    cellDist_le (hsame y hy)
  have hz' : ∀ y, z' ∈ cell v K β ρ y → cellDist v (cell v K β ρ y) z' ≤ D := fun y hy => by
    have h1 : z ∉ cell v K β ρ y := fun h => hsame y h hy
    have := cellDist_le (v := v) (z := z') h1
    rwa [norm_sub_rev] at this
  have hpt : ∀ y, (cellDist v (cell v K β ρ y) z - cellDist v (cell v K β ρ y) z') ^ 2 ≤
      D * (cellDist v (cell v K β ρ y) z + cellDist v (cell v K β ρ y) z') := fun y => by
    have h := abs_cellDist_sub_le (v := v) (cell v K β ρ y) z z'
    have ha := cellDist_nonneg (v := v) (cell v K β ρ y) z
    have hb := cellDist_nonneg (v := v) (cell v K β ρ y) z'
    have h1 : (cellDist v (cell v K β ρ y) z - cellDist v (cell v K β ρ y) z') ^ 2 ≤
        |cellDist v (cell v K β ρ y) z - cellDist v (cell v K β ρ y) z'| *
          (cellDist v (cell v K β ρ y) z + cellDist v (cell v K β ρ y) z') := by
      rw [← sq_abs, sq]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h (by linarith))
  calc ∑ y, (cellDist v (cell v K β ρ y) z - cellDist v (cell v K β ρ y) z') ^ 2
      ≤ ∑ y, D * (cellDist v (cell v K β ρ y) z + cellDist v (cell v K β ρ y) z') :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = D * (∑ y, cellDist v (cell v K β ρ y) z + ∑ y, cellDist v (cell v K β ρ y) z') := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ D * (D + D) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (sum_cellDist_le hz hD0)
          (sum_cellDist_le hz' hD0)) hD0
    _ = 2 * D ^ 2 := by ring

end

end B0167

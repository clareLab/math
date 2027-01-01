module

public import B0194.Rank.RelationCoordinates

@[expose] public noncomputable section

namespace B0194.PP

open Matrix Hom
open scoped Classical

universe u

variable {R : Type u} [Ring R] {κ μ ν : Type}
  [Fintype κ] [Fintype μ] [Fintype ν]
  {ρ : SylvesterRank R}

def ofEntries (A : Matrix μ κ (End ρ)) : Hom ρ κ μ :=
  ∑ i, ∑ j, (inclusion ρ i).compose ((A i j).compose (projection ρ j))

@[simp] theorem ofEntries_entries (f : Hom ρ κ μ) : ofEntries (entries f) = f := by
  calc
    _ = (∑ i : μ, (inclusion ρ i).compose (projection ρ i)).compose
        (f.compose (∑ j : κ, (inclusion ρ j).compose (projection ρ j))) := by
      simp only [ofEntries, entries, of_apply, sum_compose, compose_sum, compose_assoc]
      rw [Finset.sum_comm]
    _ = _ := by simp [sum_inclusion_projection]

@[simp] theorem entries_ofEntries (A : Matrix μ κ (End ρ)) : entries (ofEntries A) = A := by
  ext i j
  change (projection ρ i).compose ((ofEntries A).compose (inclusion ρ j)) = _
  rw [ofEntries, sum_compose, compose_sum]
  simp only [sum_compose, compose_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp only [compose_assoc, projection_inclusion, ite_true, compose_identity]
      rw [← compose_assoc, projection_inclusion, ite_eq_left rfl, identity_compose]
    · intro k _ h
      simp only [compose_assoc, projection_inclusion, ite_eq_right h, compose_zero]
    · simp
  · intro k _ h
    apply Finset.sum_eq_zero
    intro l _
    rw [← compose_assoc, ← compose_assoc, projection_inclusion, ite_eq_right (Ne.symm h),
      zero_compose, zero_compose]
  · simp

theorem entries_injective : Function.Injective (entries (ρ := ρ) (κ := κ) (μ := μ)) :=
  Function.LeftInverse.injective ofEntries_entries

def matrixRank (A : Matrix μ κ (End ρ)) : ℝ := (ofEntries A).rank

theorem matrixRank_entries (f : Hom ρ κ μ) : matrixRank (entries f) = f.rank := by
  rw [matrixRank, ofEntries_entries]

theorem matrixRank_map (ρ : SylvesterRank R) (A : Matrix μ κ R) :
    matrixRank (A.map (scalar ρ)) = ρ.rankOf A := by
  rw [← entries_ofMatrix, matrixRank_entries, rank_ofMatrix]

theorem matrixRank_zero : matrixRank (0 : Matrix μ κ (End ρ)) = 0 := by
  rw [← entries_zero, matrixRank_entries, Hom.rank_zero]

theorem matrixRank_nonneg (A : Matrix μ κ (End ρ)) : 0 ≤ matrixRank A := by
  unfold matrixRank
  induction ofEntries A using Hom.induction with
  | h ht => exact (length_bounds ρ (split_image ρ ht.pp).1).1

theorem ofEntries_mul (A : Matrix ν μ (End ρ)) (B : Matrix μ κ (End ρ)) :
    ofEntries (A * B) = (ofEntries A).compose (ofEntries B) := by
  apply entries_injective
  rw [entries_compose, entries_ofEntries, entries_ofEntries, entries_ofEntries]

theorem matrixRank_mul (A : Matrix ν μ (End ρ)) (B : Matrix μ κ (End ρ)) :
    matrixRank (A * B) ≤ matrixRank A ∧ matrixRank (A * B) ≤ matrixRank B := by
  unfold matrixRank
  rw [ofEntries_mul]
  exact rank_compose _ _

theorem matrixRank_faithful (A : Matrix μ κ (End ρ)) (h : matrixRank A = 0) : A = 0 := by
  rw [← entries_ofEntries A, eq_zero_of_rank _ h, entries_zero]

theorem matrixRank_isUnit [DecidableEq κ] (A : Matrix κ κ (End ρ))
    (h : matrixRank A = Fintype.card κ) : IsUnit A := by
  obtain ⟨g, hg, hg'⟩ := (ofEntries A).exists_leftInverse h
  have he : entries (identity ρ κ) = (1 : Matrix κ κ (End ρ)) := by
    rw [entries_identity]
  apply isUnit_iff_exists.mpr
  refine ⟨entries g, ?_, ?_⟩
  · simpa only [entries_compose, entries_ofEntries, he] using congrArg entries hg'
  simpa only [entries_compose, entries_ofEntries, he] using congrArg entries hg

end B0194.PP

module

public import B0194.Rank.RankAverage

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {U : Type*} [Ring U] (p : SylvesterRank U) {m n : ℕ}

theorem rank_restrictColumns_le_card (A : Mat U m n) (T : Finset (Fin n)) :
    p.rank (restrictColumns A T) ≤ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    have hz : restrictColumns A ∅ = 0 := by ext; simp [restrictColumns]
    rw [hz, p.rank_zero, Finset.card_empty, Nat.cast_zero]
  | @insert j T hj ih =>
    rw [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    exact (p.rank_restrictColumns_insert A hj).trans (add_le_add ih le_rfl)

theorem rank_le_card_add_card (A : Mat U m n) (S : Finset (Fin m)) (T : Finset (Fin n))
    (h : ∀ i j, i ∉ S → j ∉ T → A i j = 0) : p.rank A ≤ (S.card : ℝ) + T.card := by
  let D := restrictColumns (1 : Mat U m m) S
  let B := restrictColumns A T
  have he : A = D * (A - B) + B := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    have hd (k) : D i k = if k = i then (if i ∈ S then 1 else 0) else 0 := by
      by_cases hk : k = i
      · subst k
        simp [D, restrictColumns]
      · simp [D, restrictColumns, hk, Ne.symm hk]
    simp only [hd, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hi : i ∈ S
    · simp [hi]
    · by_cases hj : j ∈ T
      · simp [hi, hj, B, restrictColumns]
      · simp [hi, hj, B, restrictColumns, h i j hi hj]
  calc
    p.rank A = p.rank (D * (A - B) + B) := congrArg _ he
    _ ≤ _ := (p.rank_add_le _ _).trans (add_le_add
      ((p.rank_mul_le_left D _).trans (p.rank_restrictColumns_le_card _ S))
      (p.rank_restrictColumns_le_card A T))

theorem rank_le_boundary (A : Mat U m n) (a b : ℕ)
    (h : ∀ i j, i.val + a < m → b ≤ j.val → A i j = 0) :
    p.rank A ≤ (a : ℝ) + b := by
  let S := Finset.univ.filter fun i : Fin m => m ≤ i.val + a
  let T := Finset.univ.filter fun j : Fin n => j.val < b
  have hs : S.card ≤ a := by
    rw [← Finset.card_range a]
    apply Finset.card_le_card_of_injOn (fun i : Fin m => m - 1 - i.val)
    · intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by dsimp only; omega)
    · intro i _ j _ he
      dsimp only at he
      exact Fin.ext (by omega)
  have ht : T.card ≤ b := by
    rw [← Finset.card_range b]
    exact Finset.card_le_card_of_injOn Fin.val
      (fun _ hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ he => Fin.ext he)
  refine (p.rank_le_card_add_card A S T ?_).trans (add_le_add
    (Nat.cast_le.mpr hs) (Nat.cast_le.mpr ht))
  intro i j hi hj
  apply h i j
  · exact lt_of_not_ge fun hh => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
  · exact le_of_not_gt fun hh => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)

theorem rank_sub_mul_le {l : ℕ} (A B : Mat U m n) (C D : Mat U n l) :
    p.rank (A * C - B * D) ≤ p.rank (A - B) + p.rank (C - D) := by
  have he : A * C - B * D = (A - B) * C + B * (C - D) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [he]
  exact (p.rank_add_le _ _).trans
    (add_le_add (p.rank_mul_le_left _ _) (p.rank_mul_le_right _ _))

theorem rank_sub_le_sum (A B C : Mat U m n) :
    p.rank (A - C) ≤ p.rank (A - B) + p.rank (B - C) := by
  have h := p.rank_add_le (A - B) (B - C)
  rwa [sub_add_sub_cancel] at h

end B0194.SylvesterRank

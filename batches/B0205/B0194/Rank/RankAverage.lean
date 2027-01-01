module

public import B0194.Rank.RankCongruence

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {R : Type*} [Ring R] (r s : SylvesterRank R) {m n : ℕ}

def average : SylvesterRank R where
  rank A := (r.rank A + s.rank A) / 2
  rank_nonneg A := by have := r.rank_nonneg A; have := s.rank_nonneg A; positivity
  rank_zero a b := by rw [r.rank_zero, s.rank_zero]; norm_num
  rank_one := by rw [r.rank_one, s.rank_one]; norm_num
  rank_mul_le_left A B :=
    div_le_div_of_nonneg_right (add_le_add (r.rank_mul_le_left A B)
      (s.rank_mul_le_left A B)) (by norm_num)
  rank_mul_le_right A B :=
    div_le_div_of_nonneg_right (add_le_add (r.rank_mul_le_right A B)
      (s.rank_mul_le_right A B)) (by norm_num)
  rank_directSum A B := by rw [r.rank_directSum, s.rank_directSum]; ring
  le_rank_upperTriangular A C B := by
    linarith [r.le_rank_upperTriangular A C B, s.le_rank_upperTriangular A C B]

def restrictColumns (A : Mat R m n) (T : Finset (Fin n)) : Mat R m n :=
  fun i j => if j ∈ T then A i j else 0

theorem rank_restrictColumns_mono (A : Mat R m n) {T U : Finset (Fin n)} (h : T ⊆ U) :
    r.rank (restrictColumns A T) ≤ r.rank (restrictColumns A U) := by
  let D := diagonal fun j => if j ∈ T then (1 : R) else 0
  have he : restrictColumns A U * D = restrictColumns A T := by
    ext i j
    by_cases hj : j ∈ T
    · simp [D, Matrix.mul_diagonal, restrictColumns, hj, h hj]
    · simp [D, Matrix.mul_diagonal, restrictColumns, hj]
  rw [← he]
  exact r.rank_mul_le_left _ _

theorem rank_restrictColumns_insert (A : Mat R m n) {T : Finset (Fin n)}
    {j : Fin n} (hj : j ∉ T) :
    r.rank (restrictColumns A (insert j T)) ≤ r.rank (restrictColumns A T) + 1 := by
  let X : Mat R m 1 := fun i _ => A i j
  let Y : Mat R 1 n := fun _ k => if k = j then 1 else 0
  have he : restrictColumns A (insert j T) = restrictColumns A T + X * Y := by
    ext i k
    rw [Matrix.add_apply, Matrix.mul_apply]
    by_cases h : k = j <;> simp [h, restrictColumns, hj, X, Y]
  have hl := r.rank_le_width X
  rw [Nat.cast_one] at hl
  rw [he]
  exact (r.rank_add_le _ _).trans (add_le_add le_rfl ((r.rank_mul_le_left X Y).trans hl))

theorem eq_of_integral_average
    (h : ∀ a b (B : Mat R a b), ∃ z : ℤ, (r.rank B + s.rank B) / 2 = z)
    (A : Mat R m n) : r.rank A = s.rank A ∧ ∃ z : ℤ, r.rank A = z := by
  have he (T : Finset (Fin n)) : r.rank (restrictColumns A T) = s.rank (restrictColumns A T) := by
    induction T using Finset.induction_on with
    | empty =>
      have hz : restrictColumns A ∅ = 0 := by ext; simp [restrictColumns]
      rw [hz, rank_zero, rank_zero]
    | @insert j T hj ih =>
      have h₁ := r.rank_restrictColumns_mono A (Finset.subset_insert j T)
      have h₂ := s.rank_restrictColumns_mono A (Finset.subset_insert j T)
      have h₃ := r.rank_restrictColumns_insert A hj
      have h₄ := s.rank_restrictColumns_insert A hj
      obtain ⟨x, hx⟩ := h _ _ (restrictColumns A T)
      obtain ⟨y, hy⟩ := h _ _ (restrictColumns A (insert j T))
      rcases le_or_gt y x with h' | h'
      · have : (y : ℝ) ≤ x := by exact_mod_cast h'
        linarith
      · have : (x : ℝ) + 1 ≤ y := by exact_mod_cast (show x + 1 ≤ y by omega)
        linarith
  have hu : restrictColumns A Finset.univ = A := by ext; simp [restrictColumns]
  have hh := he Finset.univ
  rw [hu] at hh
  obtain ⟨z, hz⟩ := h _ _ A
  exact ⟨hh, z, by linarith⟩

end B0194.SylvesterRank

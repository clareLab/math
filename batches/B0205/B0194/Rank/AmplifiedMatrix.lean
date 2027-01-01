module

public import B0194.Rank.Amplification

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {U C : Type*} [Ring U] [Fintype C] [DecidableEq C] [Nonempty C]
  (p : SylvesterRank U)

theorem amplification_matrix_faithful (hz : ∀ n (A : Mat U n n), p.rank A = 0 → A = 0)
    (n : ℕ) (A : Mat (Matrix C C U) n n) (ha : (p.amplification C).rank A = 0) : A = 0 :=
  Matrix.ext fun i j => p.amplification_faithful hz _ <|
    ((p.amplification C).rank_eq_zero_iff A).mp ha i j

theorem amplification_matrix_isUnit (hu : ∀ n (A : Mat U n n), p.rank A = n → IsUnit A)
    (n : ℕ) (A : Mat (Matrix C C U) n n) (ha : (p.amplification C).rank A = n) :
    IsUnit A := by
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change p.rankOf (flatten A) / Fintype.card C = n at ha
  by_cases hn : n = 0
  · subst n
    exact isUnit_iff_exists.mpr ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  let : NeZero n := ⟨hn⟩
  have ht : (p.amplification (Fin n × C)).scalarRank (flatten A) = 1 := by
    rw [scalarRank_amplification]
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, (div_eq_iff hc).mp ha]
    exact div_self (by positivity)
  obtain ⟨B, hl, hr⟩ := isUnit_iff_exists.mp (p.amplification_isUnit hu _ ht)
  let X : Mat (Matrix C C U) n n := fun i j a b => B (i, a) (j, b)
  have he (Y : Mat (Matrix C C U) n n) (hy : flatten Y = 1) : Y = 1 := by
    ext i j a b
    by_cases hij : i = j <;> simpa [flatten, Matrix.one_apply, hij] using
      congrArg (fun M => M (i, a) (j, b)) hy
  exact isUnit_iff_exists.mpr ⟨X, he _ (by rw [flatten_mul]; exact hl),
    he _ (by rw [flatten_mul]; exact hr)⟩

end B0194.SylvesterRank

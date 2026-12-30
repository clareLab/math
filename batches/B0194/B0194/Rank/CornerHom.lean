module

public import B0194.Rank.CornerRank

@[expose] public noncomputable section

namespace B0194.Corner

open Matrix

variable {R T : Type*} [Ring R] [Ring T] {e a b : R} (h : e * e = e)
  (v : T →ₙ+* R) (hab : a * b = v 1) (hba : b * a = e)

theorem left_mul (x : T) : v 1 * v x = v x := by rw [← map_mul, one_mul]

theorem right_mul (x : T) : v x * v 1 = v x := by rw [← map_mul, mul_one]

def hom (hab : a * b = v 1) (hba : b * a = e) : T →+* Corner h where
  toFun x := (⟨b * v x * a, by
    change e * _ = _ ∧ _ * e = _
    rw [← hba]
    constructor
    · rw [← mul_assoc, ← mul_assoc, mul_assoc b a b, hab, mul_assoc b, left_mul]
    rw [mul_assoc, ← mul_assoc a b a, hab, ← mul_assoc, mul_assoc b, right_mul]⟩ :
      ↥(cornerSubring e))
  map_zero' := by
    apply injective h
    change b * v 0 * a = 0
    simp
  map_one' := by
    apply injective h
    change b * v 1 * a = e
    rw [← hab, ← mul_assoc, hba, mul_assoc, hba, h]
  map_add' x y := by
    apply injective h
    change b * v (x + y) * a = b * v x * a + b * v y * a
    rw [map_add, mul_add, add_mul]
  map_mul' x y := by
    apply injective h
    change b * v (x * y) * a = b * v x * a * (b * v y * a)
    rw [map_mul, mul_assoc (b * v x) a, ← mul_assoc a, ← mul_assoc a, hab, left_mul]
    simp only [mul_assoc]

theorem val_hom (x : T) : val h (hom h v hab hba x) = b * v x * a := rfl

theorem val_hom_inverse (x : T) : a * val h (hom h v hab hba x) * b = v x := by
  rw [val_hom, ← mul_assoc, ← mul_assoc, hab, left_mul, mul_assoc, hab, right_mul]

theorem rankOf_le_of_sandwich (p : SylvesterRank R) {κ μ : Type*} [Fintype κ] [Fintype μ]
    (A B : Matrix μ κ R) (x y : R) (he : ∀ i j, A i j = x * B i j * y) :
    p.rankOf A ≤ p.rankOf B := by
  classical
  have hh : A = diagonal (fun _ => x) * B * diagonal (fun _ => y) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, he]
  rw [hh]
  exact (p.rankOf_mul_le_left _ _).trans (p.rankOf_mul_le_right _ _)

theorem rank_hom (p : SylvesterRank R) (hp : 0 < p.scalarRank e)
    {m n : ℕ} (A : Mat T m n) :
    (rank h p hp).rank (A.map (hom h v hab hba)) = p.rank (A.map v) / p.scalarRank e := by
  change p.rank ((A.map _).map (val h)) / _ = _
  rw [← p.rankOf_fin, ← p.rankOf_fin]
  congr 1
  exact le_antisymm (rankOf_le_of_sandwich p _ _ b a (fun _ _ => rfl))
    (rankOf_le_of_sandwich p _ _ a b fun i j => (val_hom_inverse h v hab hba (A i j)).symm)

end B0194.Corner

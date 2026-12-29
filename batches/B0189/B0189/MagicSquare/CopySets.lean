module

public import B0189.MagicSquare.Vectors

@[expose] public section

noncomputable section

namespace B0189.MagicSquare

open Statements

def copies (i : Fin 6) (f : Outcome → Bool) : Finset SquareCopy :=
  Finset.univ.filter fun x => x.1.1 = i ∧ f x.1.2

theorem mem_copies (i : Fin 6) (f : Outcome → Bool) (x : SquareCopy) :
    x ∈ copies i f ↔ x.1.1 = i ∧ f x.1.2 := by simp [copies]

theorem copies_card (i : Fin 6) (f : Outcome → Bool) :
    (copies i f).card = ∑ x, if f x then squareMultiplicity (i, x) else 0 := by
  have he : (copies i f).card = ∑ _x ∈ copies i f, (1 : ℕ) := by simp
  rw [he, copies, Finset.sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : f x = true <;> simp [h]
  · intro j _ hj
    simp [hj]
  · simp

theorem all_card (i : Fin 6) : (copies i (fun _ => true)).card = 240 := by
  simpa [copies_card] using context_card i

theorem copies_le (i : Fin 6) (f : Outcome → Bool) : (copies i f).card ≤ 240 := by
  rw [copies_card, ← context_card i]
  exact Finset.sum_le_sum fun x _ => by split <;> simp

theorem first_card : (copies 0 (fun x => !(x.1 || x.2))).card = 63 := by
  rw [copies_card, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  decide

theorem copies_inter (i : Fin 6) (f g : Outcome → Bool) :
    copies i f ∩ copies i g = copies i (fun x => f x && g x) := by
  ext x
  simp [mem_copies, and_assoc, and_left_comm, and_comm]

theorem copies_conflict {i : Fin 6} {f g : Outcome → Bool}
    {x y : SquareCopy} (hx : x ∈ copies i f) (hy : y ∈ copies i g) (h : x ≠ y) :
    ¬ compatible x y := by
  rintro (e | ⟨he, _⟩)
  · exact h e
  · exact he (((mem_copies _ _ _).mp hx).1.trans ((mem_copies _ _ _).mp hy).1.symm)

def rowNumber (i : Fin 3) := (rowIndex i (false, false)).1

def colNumber (j : Fin 3) := (columnIndex j (false, false)).1

theorem cross_conflict {i j : Fin 3} {x y : SquareCopy}
    (hx : x.1.1 = rowNumber i) (hy : y.1.1 = colNumber j)
    (h : rowBit j x.1.2 ≠ columnBit i j y.1.2) : ¬ compatible x y := by
  have hr : ∀ (u v : Fin 3) (z : Outcome),
      squareSign (rowNumber u, z) ((colNumber v).val - 3) = rowBit v z := by decide +kernel
  have hc : ∀ (u v : Fin 3) (z : Outcome),
      squareSign (colNumber v, z) (rowNumber u).val = columnBit u v z := by decide +kernel
  have hi : (rowNumber i).val < 3 := i.isLt
  have hj : 3 ≤ (colNumber j).val := Nat.le_add_left _ _
  rintro (e | ⟨_, he, _⟩)
  · subst y
    rw [← hx] at hi
    rw [← hy] at hj
    omega
  · apply he
    have hu : x.1 = (rowNumber i, x.1.2) := Prod.ext hx rfl
    have hv : y.1 = (colNumber j, y.1.2) := Prod.ext hy rfl
    rw [hu, hv]
    exact ⟨hi, hj, by rw [hr, hc]; exact h⟩

end B0189.MagicSquare

end

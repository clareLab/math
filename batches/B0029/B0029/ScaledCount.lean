module

public import B0029.UpperEnd

@[expose] public section

namespace B0029

variable {a b c g i j u v : ℕ}

theorem scaledCount_superadd (c a i j : ℕ) :
    scaledCount c a i + scaledCount c a j ≤ scaledCount c a (i + j) := by
  have h := Nat.div_add_div_le_add_div (x := c * i) (y := c * j) (z := a)
  unfold scaledCount
  rw [Nat.mul_add]
  omega

theorem scaledCount_subadd (pos : 0 < b) (c i j : ℕ) :
    scaledCount c b (i + j) ≤ scaledCount c b i + scaledCount c b j + 1 := by
  unfold scaledCount
  rw [Nat.mul_add, Nat.add_div pos]
  split <;> omega

theorem scaledCount_anti_den (pos : 0 < a) (le : a ≤ b) (c i : ℕ) :
    scaledCount c b i ≤ scaledCount c a i :=
  Nat.add_le_add_left (Nat.div_le_div_left le pos) _

theorem scaledCount_succ_ge (pos : 0 < a) (hle : a * g ≤ c) (i : ℕ) :
    scaledCount c a i + g + 1 ≤ scaledCount c a (i + 1) := by
  have h : g ≤ c / a := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  have one : g + 1 ≤ scaledCount c a 1 := by unfold scaledCount; rw [Nat.mul_one]; omega
  have := scaledCount_superadd c a i 1
  omega

theorem scaledCount_add_lt (pos : 0 < a) (le : a ≤ b) (hle : a * g ≤ c)
    (step : j ≤ v) (more : i + (v - j) < u)
    (positive : 0 < g) (either : a < b ∨ (a = b ∧ i = j)) :
    scaledCount c a i + scaledCount c b v + (g - (b - a)) <
      scaledCount c a u + scaledCount c b j := by
  rcases either with lt|⟨rfl, rfl⟩
  · have l := scaledCount_succ_ge pos hle (i + (v - j))
    have r := scaledCount_mono c a (show i + (v - j) + 1 ≤ u by omega)
    have split := scaledCount_superadd c a i (v - j)
    have up := scaledCount_subadd (pos.trans_le le) c j (v - j)
    rw [Nat.add_sub_of_le step] at up
    have := scaledCount_anti_den pos le c (v - j)
    omega
  have x := scaledCount_succ_ge pos hle v
  have y := scaledCount_mono c a (show v + 1 ≤ u by omega)
  omega

theorem scaledCount_lt_of_le (pos : 0 < a) (le : a ≤ b) (hle : b * g ≤ c)
    (limit : i ≤ a) (many : i + (b - a) < j) :
    scaledCount c a i + (b - a) + g < scaledCount c b j := by
  have pb := pos.trans_le le
  have excess : c * i / a ≤ c :=
    (Nat.div_le_div_right (Nat.mul_le_mul_left c limit)).trans_eq (Nat.mul_div_cancel _ pos)
  have ratio : c * i / a ≤ c * (i + (b - a)) / b := by
    apply (Nat.le_div_iff_mul_le pb).mpr
    calc
      _ = c * i / a * a + c * i / a * (b - a) := by rw [← Nat.mul_add, Nat.add_sub_of_le le]
      _ ≤ c * i + c * (b - a) := Nat.add_le_add (Nat.div_mul_le_self ..)
        (Nat.mul_le_mul_right _ excess)
      _ = _ := (Nat.mul_add ..).symm
  have first : scaledCount c a i + (b - a) ≤ scaledCount c b (i + (b - a)) := by
    unfold scaledCount; omega
  have last := scaledCount_succ_ge pb hle (i + (b - a))
  have := scaledCount_mono c b (show i + (b - a) + 1 ≤ j from many)
  omega

end B0029

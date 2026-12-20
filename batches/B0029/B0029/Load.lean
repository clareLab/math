module

public import B0029.Height

@[expose] public section

namespace B0029

variable {a b c g i j u v : ℕ}

theorem superadd (c a i j : ℕ) :
    load c a i + load c a j ≤ load c a (i + j) := by
  have h := Nat.div_add_div_le_add_div (x := c * i) (y := c * j) (z := a)
  unfold load
  rw [Nat.mul_add]
  omega

theorem upper (pos : 0 < b) (c i j : ℕ) :
    load c b (i + j) ≤ load c b i + load c b j + 1 := by
  unfold load
  rw [Nat.mul_add, Nat.add_div pos]
  split <;> omega

theorem density (pos : 0 < a) (le : a ≤ b) (c i : ℕ) : load c b i ≤ load c a i :=
  Nat.add_le_add_left (Nat.div_le_div_left le pos) _

theorem extra (pos : 0 < a) (room : a * g ≤ c) (i : ℕ) :
    load c a i + g + 1 ≤ load c a (i + 1) := by
  have h : g ≤ c / a := (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm])
  have one : g + 1 ≤ load c a 1 := by unfold load; rw [Nat.mul_one]; omega
  have := superadd c a i 1
  omega

theorem forward_load (pos : 0 < a) (le : a ≤ b) (room : a * g ≤ c)
    (step : j ≤ v) (more : i + (v - j) < u)
    (positive : 0 < g) (either : a < b ∨ (a = b ∧ i = j)) :
    load c a i + load c b v + (g - (b - a)) < load c a u + load c b j := by
  rcases either with lt|⟨rfl, rfl⟩
  · have l := extra pos room (i + (v - j))
    have r := load_mono c a (show i + (v - j) + 1 ≤ u by omega)
    have split := superadd c a i (v - j)
    have up := upper (pos.trans_le le) c j (v - j)
    rw [Nat.add_sub_of_le step] at up
    have := density pos le c (v - j)
    omega
  have x := extra pos room v
  have y := load_mono c a (show v + 1 ≤ u by omega)
  omega

theorem wrap_load (pos : 0 < a) (le : a ≤ b) (room : b * g ≤ c)
    (limit : i ≤ a) (many : i + (b - a) < j) :
    load c a i + (b - a) + g < load c b j := by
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
  have first : load c a i + (b - a) ≤ load c b (i + (b - a)) := by unfold load; omega
  have last := extra pb room (i + (b - a))
  have := load_mono c b (show i + (b - a) + 1 ≤ j from many)
  omega

end B0029

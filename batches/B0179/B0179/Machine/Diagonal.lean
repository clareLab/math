module

public import B0179.Machine.Coordinate

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

open scoped Classical

variable (F : Type u) [Field F] {n : ℕ}

def constant (c : F) : RM F n n := diagonal fun _ => c

def powers (a : Fin n → ℕ) : RM F n n := diagonal fun i => 2 ^ a i

def testInverse (a : Fin n → ℕ) : RM F n n := diagonal fun i => (2 ^ a i - 1)⁻¹

theorem constant_comm (A : RM F n n) (c : F) :
    constant F c * A = A * constant F c := by
  ext i j
  simp [constant, diagonal_mul, mul_diagonal, mul_comm]

theorem powers_comm (a : Fin n → ℕ) (D : Fin n → Prop) :
    powers F a * projection F D = projection F D * powers F a := by
  ext i j
  by_cases h : i = j <;> simp [powers, projection, mul_diagonal, h, mul_comm]

theorem projection_sub {D E : Fin n → Prop} (h : ∀ i, D i → E i) :
    projection F D = projection F E * projection F D := by
  ext i j
  rw [projection_mul, projection_apply]
  by_cases hd : D i
  · simp [hd, h i hd]
  · simp [hd]

theorem projection_split {D E G : Fin n → Prop}
    (h : ∀ i, D i ↔ E i ∨ G i) (hd : ∀ i, E i → ¬G i) :
    projection F D = projection F E + projection F G := by
  ext i j
  simp only [Matrix.add_apply, projection_apply, h]
  split_ifs <;> simp_all <;> grind

theorem powers_zero {a : Fin n → ℕ} {D : Fin n → Prop} (h : ∀ i, D i → a i = 0) :
    powers F a * projection F D = projection F D := by
  ext i j
  rw [powers, diagonal_mul, projection_apply]
  split
  · next H => simp [h i H.1]
  · simp

theorem powers_positive [CharZero F] {a : Fin n → ℕ} {D : Fin n → Prop}
    (h : ∀ i, D i → a i ≠ 0) :
    projection F D = testInverse F a * (powers F a - 1) * projection F D := by
  ext i j
  rw [mul_projection, testInverse, diagonal_mul, Matrix.sub_apply, powers, projection_apply]
  by_cases hi : D j
  · by_cases hij : i = j
    · subst j
      have hn : (2 : F) ^ a i ≠ 1 := by
        exact_mod_cast (show (2 : ℕ) ^ a i ≠ 1 from
          (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (h i hi)).ne')
      simp [hi, inv_mul_cancel₀ (sub_ne_zero.mpr hn)]
    · simp [hi, hij]
  · by_cases hij : i = j <;> simp [hij, hi]

theorem constant_inverse [CharZero F] :
    constant F (n := n) 2⁻¹ * constant F 2 = 1 := by
  ext i j
  by_cases h : i = j <;> simp [constant, h, Matrix.one_apply]

theorem injection_shift [CharZero F] {D : Fin n → Prop} {f : Fin n → Fin n}
    {a : Fin n → ℕ} (s : Shift)
    (h : ∀ i, D i → a (f i) = s.apply (a i))
    (hd : s = Shift.down → ∀ i, D i → 0 < a i) :
    powers F a * injection F D f = injection F D f *
      shiftMatrix (constant F 2) (constant F 2⁻¹) s * powers F a := by
  have he (i : Fin n) (hi : D i) : (2 : F) ^ a (f i) =
      (match s with | .up => 2 | .stay => 1 | .down => 2⁻¹) * 2 ^ a i := by
    rw [h i hi]
    cases s with
    | stay => simp [Shift.apply]
    | up => simp [Shift.apply, pow_succ']
    | down =>
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hd rfl i hi).ne'
      rw [hk, Shift.apply, Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ']
      simp
  ext i j
  simp only [powers, diagonal_mul, mul_diagonal]
  by_cases hij : D j ∧ i = f j
  · rw [hij.2, he j hij.1]
    cases s <;> simp [shiftMatrix, constant, mul_diagonal, injection, hij.1]
  · cases s <;> simp [shiftMatrix, constant, mul_diagonal, injection, hij]

end B0179.Machine

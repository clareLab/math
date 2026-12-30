module

public import B0191.Hyperlinear.ResolventOrder

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

variable {d : ℕ} {A B : ComplexMatrix d}

theorem resolvent_mul_self (ha : A.PosSemidef) :
    resolvent A * A = 1 - resolvent A := by
  have h := resolvent_mul ha
  rw [mul_add, mul_one] at h
  exact eq_sub_of_add_eq' h

theorem self_mul_resolvent (ha : A.PosSemidef) :
    A * resolvent A = 1 - resolvent A := by
  have h := mul_resolvent ha
  rw [add_mul, one_mul] at h
  exact eq_sub_of_add_eq' h

def quadraticForm (A L X : ComplexMatrix d) : ComplexMatrix d :=
  X * A * star X + (L - X) * star (L - X)

theorem quadraticForm_add (ha : A.PosSemidef) (L Y : ComplexMatrix d) :
    quadraticForm A L (L * resolvent A + Y) =
      L * (1 - resolvent A) * star L + Y * (1 + A) * star Y := by
  let R := resolvent A
  have hr : star R = R := (resolvent_posDef ha).isHermitian
  have hl : L * R * A = L - L * R := by
    rw [mul_assoc, resolvent_mul_self ha, mul_sub, mul_one]
  have hu : A * star (L * R) = star (L - L * R) := by
    rw [star_sub, star_mul, hr, ← mul_assoc, self_mul_resolvent ha, sub_mul, one_mul]
  have hv : L * (1 - R) = L - L * R := by rw [mul_sub, mul_one]
  change quadraticForm A L (L * R + Y) = L * (1 - R) * star L + _
  rw [quadraticForm, ← sub_sub, add_mul, hl, star_add, star_sub (L - L * R) Y,
    add_mul, mul_add, mul_add, mul_assoc Y A (star (L * R)), hu, hv]
  simp only [star_sub, add_mul, mul_add, sub_mul, mul_sub, mul_one]
  abel

theorem quadraticForm_eq (ha : A.PosSemidef) (L X : ComplexMatrix d) :
    quadraticForm A L X =
      L * (1 - resolvent A) * star L +
      (X - L * resolvent A) * (1 + A) * star (X - L * resolvent A) := by
  have h := quadraticForm_add ha L (X - L * resolvent A)
  rwa [show L * resolvent A + (X - L * resolvent A) = X by abel] at h

theorem quadraticForm_min (ha : A.PosSemidef) (L X : ComplexMatrix d) :
    (quadraticForm A L X - L * (1 - resolvent A) * star L).PosSemidef := by
  rw [quadraticForm_eq ha, add_sub_cancel_left]
  exact (Matrix.PosSemidef.one.add ha).mul_mul_conjTranspose_same _

theorem resolvent_variation (ha : A.PosSemidef) (hb : B.PosSemidef) :
    1 - resolvent B + (resolvent A - resolvent B) * (1 + B) *
        star (resolvent A - resolvent B) =
      1 - resolvent A + resolvent A * (B - A) * star (resolvent A) := by
  have h := quadraticForm_eq hb 1 (resolvent A)
  have he := quadraticForm_add ha 1 0
  simp only [one_mul, star_one, mul_one, add_zero, zero_mul] at h he
  rw [← h, ← he, quadraticForm, quadraticForm, mul_sub _ B A,
    sub_mul (resolvent A * B)]
  abel

theorem resolvent_intertwining (ha : A.PosSemidef) (L : ComplexMatrix d) :
    resolventCommutator A L * (1 + A) * star (resolventCommutator A L) =
      resolvent A * (L * A * star L) * star (resolvent A) +
        (1 - resolvent A) * (L * star L) * star (1 - resolvent A) -
        L * (1 - resolvent A) * star L := by
  have hh := quadraticForm_eq ha L (resolvent A * L)
  rw [resolventCommutator, eq_sub_iff_add_eq', ← hh, quadraticForm,
    show L - resolvent A * L = (1 - resolvent A) * L by rw [sub_mul, one_mul]]
  simp only [star_mul, mul_assoc]

end

end B0191

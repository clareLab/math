module

public import B0189.MagicSquare.Involutions

@[expose] public section

namespace B0189

variable {R : Type} [Ring R] [Algebra ℂ R]

theorem eq_of_add_self_eq {a b : R} (h : a + a = b + b) : a = b := by
  have he : (2 : ℂ) • a = (2 : ℂ) • b := by simpa only [two_smul] using h
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have he' := congrArg (fun x => (2 : ℂ)⁻¹ • x) he
  simpa only [inv_smul_smul₀ h2] using he'

theorem equivalent_idempotents_of_involution {P Q E S : R}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hEE : E * E = 1) (he : E * P * E = Q)
    (hs : S + S = (P + Q) + E * (P + Q)) :
    S * S = S ∧ ∃ X Y : R, X * Y = P ∧ Y * X = S := by
  have he' : P * E = E * Q := by
    rw [← he, ← mul_assoc E (E * P), ← mul_assoc, hEE, one_mul]
  have he'' : Q * E = E * P := by
    rw [← he, mul_assoc (E * P), hEE, mul_one]
  let L := P + Q
  have hL : L * L = L := by
    unfold L
    rw [mul_add, add_mul, add_mul, hP, hQ, hQP, hPQ, zero_add, add_zero]
  have hel : L * E = E * L := by
    unfold L
    rw [add_mul, he', he'', add_comm, mul_add]
  have hPL : P * L = P := by rw [show L = P + Q from rfl, mul_add, hP, hPQ, add_zero]
  have hQL : Q * L = Q := by rw [show L = P + Q from rfl, mul_add, hQP, hQ, zero_add]
  have hLP : L * P = P := by rw [show L = P + Q from rfl, add_mul, hP, hQP, add_zero]
  change S + S = L + E * L at hs
  have hSL : S * L = S := by
    apply eq_of_add_self_eq
    rw [← add_mul, hs, add_mul, hL, mul_assoc, hL]
  have hSE : S * E = S := by
    apply eq_of_add_self_eq
    rw [← add_mul, hs, add_mul, mul_assoc, hel, ← mul_assoc, hEE, one_mul, add_comm]
  have hss : S * S = S := by
    apply eq_of_add_self_eq
    rw [← mul_add, hs, mul_add, hSL, ← mul_assoc, hSE, hSL]
    exact hs
  refine ⟨hss, P * (S + S), S * P, ?_, ?_⟩
  · rw [mul_assoc P, ← mul_assoc (S + S), add_mul, hss, ← mul_assoc, hs, mul_add,
      hPL, ← mul_assoc, he', mul_assoc E, hQL, add_mul, hP, mul_assoc E, hQP, mul_zero,
      add_zero]
  · rw [← mul_assoc, mul_assoc S P P, hP, hs, mul_add, mul_assoc S P L, hPL,
      mul_assoc S P (E * L), ← mul_assoc P E L, he', mul_assoc E Q L, hQL,
      ← mul_assoc S E Q, hSE, ← mul_add]
    exact hSL

theorem complementary_idempotents_of_involution {P Q E S : R}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (hEE : E * E = 1) (he : E * P * E = Q)
    (hs : S + S = (P + Q) - E * (P + Q)) :
    S * S = S ∧ (P + Q - S) * (P + Q - S) = P + Q - S ∧
    (∃ X Y : R, X * Y = P ∧ Y * X = S) ∧
    ∃ X Y : R, X * Y = P ∧ Y * X = P + Q - S := by
  have hn := equivalent_idempotents_of_involution hP hQ hPQ hQP
    (E := -E) (by rw [neg_mul_neg, hEE]) (by rw [neg_mul, neg_mul_neg, he])
    (S := S) (by rw [neg_mul, ← sub_eq_add_neg, hs])
  have hp := equivalent_idempotents_of_involution hP hQ hPQ hQP hEE he
    (S := P + Q - S) (by rw [sub_add_sub_comm, hs]; abel)
  exact ⟨hn.1, hp.1, hn.2, hp.2⟩

end B0189

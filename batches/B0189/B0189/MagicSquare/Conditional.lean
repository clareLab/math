module

public import B0189.MagicSquare.Clique

@[expose] public section

namespace B0189.MagicSquare

variable {R : Type} [Ring R]

structure ConditionalSquare (P Q B C D E F G H I : R) : Prop where
  first : (1 - 2 * Q) * B * C = 1
  second : D * E * F = 1
  third : G * H * I = 1
  column_first : (1 - 2 * Q) * D * G = 1
  column_second : B * E * H = 1
  column_third : C * F * I = 1 - 2 * (P + Q)
  first_comm : (1 - 2 * Q) * D = D * (1 - 2 * Q)
  second_comm : B * E = E * B
  third_comm : C * F = F * C
  support : (1 - 2 * (P + Q)) * D = D * (1 - 2 * (P + Q))
  outside : (1 + (1 - 2 * (P + Q))) * E = 1 + (1 - 2 * (P + Q))
  central : (1 - 2 * (P + Q)) * E = E * (1 - 2 * (P + Q))
  bb : B * B = 1
  cc : C * C = 1
  dd : D * D = 1
  ee : E * E = 1
  ff : F * F = 1
  gg : G * G = 1
  hh : H * H = 1
  ii : I * I = 1

variable {P Q B C D E F G H I S : R}

theorem triple {A B C J : R} (h : A * B * C = J) (hc : C * C = 1) :
    A * B = J * C := by rw [← h, mul_assoc, hc, mul_one]

theorem commute_sign [Algebra ℂ R] {L A : R}
    (h : (1 - 2 * L) * A = A * (1 - 2 * L)) : L * A = A * L := by
  apply eq_of_add_self_eq
  rwa [two_mul, sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, add_mul, mul_add] at h

namespace ConditionalSquare

variable [Algebra ℂ R] (h : ConditionalSquare P Q B C D E F G H I)

include h

theorem swap (hp : P * P = P) (hq : Q * Q = Q) (hpq : P * Q = 0) (hqp : Q * P = 0) :
    E * Q * E = P ∧ E * P * E = Q := by
  have hc := triple h.first h.cc
  have hf := triple h.second h.ff
  have hg := triple h.column_first h.gg
  have hh := triple h.column_second h.hh
  have hi := triple h.third h.ii
  rw [one_mul] at hc hf hg hh hi
  rw [h.first_comm] at hg
  rw [h.second_comm] at hh
  have he := triple h.column_third h.ii
  rw [h.third_comm] at he
  apply magicSquare_interchange hp hq hpq hqp h.dd h.ee h.bb (commute_sign h.support)
  rw [hf, hc, hg, hh, hi, he]

theorem support_eq (hs : S + S = 1 - E) :
    S + S = (P + Q) - E * (P + Q) := by
  have he := h.outside
  have hc := commute_sign h.central
  rw [two_mul, add_mul, one_mul, sub_mul, one_mul, add_mul, hc] at he
  apply eq_of_add_self_eq
  rw [hs]
  calc
    _ = (1 + (1 - (P + Q + (P + Q)))) -
        (E + (E - (E * (P + Q) + E * (P + Q)))) +
        ((P + Q) - E * (P + Q) + ((P + Q) - E * (P + Q))) := by abel
    _ = _ := by rw [he, sub_self, zero_add]

theorem dimensions (d : IdempotentDimension R)
    (hp : P * P = P) (hq : Q * Q = Q) (hpq : P * Q = 0) (hqp : Q * P = 0)
    (hs : S + S = 1 - E) :
    S * S = S ∧ (P + Q - S) * (P + Q - S) = P + Q - S ∧
    d.dim P = d.dim Q ∧ d.dim P = d.dim S ∧ d.dim P = d.dim (P + Q - S) ∧
    IsGraphIdempotent P Q (P + Q - S) (E * Q) (E * P) ∧
    IsGraphIdempotent P Q S (-E * Q) (-E * P) := by
  obtain ⟨hb, ha⟩ := h.swap hp hq hpq hqp
  have he := h.support_eq hs
  obtain ⟨hs', ht, ⟨X, Y, hx, hy⟩, ⟨U, V, hu, hv⟩⟩ :=
    complementary_idempotents_of_involution hp hq hpq hqp h.ee ha he
  have hg := isGraphIdempotent_of_swap hp hq h.ee ha hb
    (S := P + Q - S) (by rw [sub_add_sub_comm, he]; abel)
  have hk := isGraphIdempotent_of_swap hp hq (E := -E) (by rw [neg_mul_neg, h.ee])
    (by rw [neg_mul, neg_mul_neg, ha]) (by rw [neg_mul, neg_mul_neg, hb])
    (S := S) (by rw [neg_mul, ← sub_eq_add_neg, he])
  refine ⟨hs', ht, ?_, ?_, ?_, hg, hk⟩
  · rw [← hg.inverse_mul]
    exact d.dim_eq_of_factorization hp hg.mul (by rw [hg.inverse_mul, hq])
  · rw [← hy]
    exact d.dim_eq_of_factorization hp hx (by rw [hy, hs'])
  · rw [← hv]
    exact d.dim_eq_of_factorization hp hu (by rw [hv, ht])

end ConditionalSquare

end B0189.MagicSquare

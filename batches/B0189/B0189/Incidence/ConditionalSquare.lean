module

public import B0189.Incidence.Extension

@[expose] public section

namespace B0189.Incidence

variable {R : Type} [Ring R] {K P Q B C D E F G H I : R}

structure ConditionalSquare (K P Q B C D E F G H I : R) : Prop where
  kk : K * K = K
  p : IsCoordinate K P
  q : IsCoordinate K Q
  b : IsCoordinate K B
  c : IsCoordinate K C
  d : IsCoordinate K D
  e : IsCoordinate K E
  f : IsCoordinate K F
  g : IsCoordinate K G
  h : IsCoordinate K H
  i : IsCoordinate K I
  first : (K - 2 * Q) * B * C = K
  second : D * E * F = K
  third : G * H * I = K
  column_first : (K - 2 * Q) * D * G = K
  column_second : B * E * H = K
  column_third : C * F * I = K - 2 * (P + Q)
  first_comm : (K - 2 * Q) * D = D * (K - 2 * Q)
  second_comm : B * E = E * B
  third_comm : C * F = F * C
  support : (K - 2 * (P + Q)) * D = D * (K - 2 * (P + Q))
  outside : (K + (K - 2 * (P + Q))) * E = K + (K - 2 * (P + Q))
  central : (K - 2 * (P + Q)) * E = E * (K - 2 * (P + Q))
  bb : B * B = K
  cc : C * C = K
  dd : D * D = K
  ee : E * E = K
  ff : F * F = K
  gg : G * G = K
  hh : H * H = K
  ii : I * I = K

namespace ConditionalSquare

variable (s : ConditionalSquare K P Q B C D E F G H I)

include s

theorem extension : MagicSquare.ConditionalSquare P Q (extend K B) (extend K C)
    (extend K D) (extend K E) (extend K F) (extend K G) (extend K H) (extend K I) := by
  have ha := sign_coordinate s.kk s.q
  have hl := sign_coordinate s.kk (s.p.add s.q)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, extend_comm s.kk s.b s.e s.second_comm,
    extend_comm s.kk s.c s.f s.third_comm, ?_, ?_, ?_,
    extend_square s.kk s.b s.bb, extend_square s.kk s.c s.cc, extend_square s.kk s.d s.dd,
    extend_square s.kk s.e s.ee, extend_square s.kk s.f s.ff, extend_square s.kk s.g s.gg,
    extend_square s.kk s.h s.hh, extend_square s.kk s.i s.ii⟩
  · rw [← extend_sign K Q, extend_triple s.kk ha s.b s.c, s.first, extend_unit]
  · rw [extend_triple s.kk s.d s.e s.f, s.second, extend_unit]
  · rw [extend_triple s.kk s.g s.h s.i, s.third, extend_unit]
  · rw [← extend_sign K Q, extend_triple s.kk ha s.d s.g, s.column_first, extend_unit]
  · rw [extend_triple s.kk s.b s.e s.h, s.column_second, extend_unit]
  · rw [extend_triple s.kk s.c s.f s.i, s.column_third, extend_sign]
  · rw [← extend_sign K Q]
    exact extend_comm s.kk ha s.d s.first_comm
  · rw [← extend_sign K (P + Q)]
    exact extend_comm s.kk hl s.d s.support
  · rw [← extend_sign K (P + Q)]
    exact extend_outside s.kk hl s.e s.outside
  · rw [← extend_sign K (P + Q)]
    exact extend_comm s.kk hl s.e s.central

theorem dimensions [Algebra ℂ R] (d : IdempotentDimension R) {S : R}
    (hp : P * P = P) (hq : Q * Q = Q) (hpq : P * Q = 0) (hqp : Q * P = 0)
    (hs : S + S = K - E) :
    S * S = S ∧ (P + Q - S) * (P + Q - S) = P + Q - S ∧
    d.dim P = d.dim Q ∧ d.dim P = d.dim S ∧ d.dim P = d.dim (P + Q - S) ∧
    MagicSquare.IsGraphIdempotent P Q (P + Q - S) (E * Q) (E * P) ∧
    MagicSquare.IsGraphIdempotent P Q S (-E * Q) (-E * P) := by
  have h : S + S = 1 - extend K E := by rw [hs, extend]; abel
  have e := s.extension.dimensions d hp hq hpq hqp h
  have he (A : R) (ha : IsCoordinate K A) : extend K E * A = E * A := by
    rw [extend, add_mul, sub_mul, one_mul, ha.left, sub_self, add_zero]
  rwa [neg_mul, neg_mul, he P s.p, he Q s.q, ← neg_mul, ← neg_mul] at e

end ConditionalSquare

end B0189.Incidence

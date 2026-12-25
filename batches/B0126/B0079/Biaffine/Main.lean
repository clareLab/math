module

public import B0079.Biaffine.Code
public import B0079.Biaffine.Count
public import B0079.Biaffine.Girth
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

namespace B0079

noncomputable section

universe u

theorem isFrobeniusSquare_galoisField (p : ℕ) [Fact p.Prime] [Fintype (GaloisField p 14)]
    [CharP (GaloisField p 14) p] : IsFrobeniusSquare (GaloisField p 14) (p ^ 7) where
  one_le := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  card_eq := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p 14 (by norm_num)]
    ring
  cast_eq_zero := by rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by norm_num)]
  sub_pow x y := sub_pow_char_pow (x := x) (y := y) (p := p) (n := 7)

end

end B0079

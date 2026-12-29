module

public import B0189.Incidence.ConditionalSquare
public import B0189.Incidence.CoordinateFrame

@[expose] public section

namespace B0189.Incidence

open MagicSquare

variable {R : Type} [Ring R] {d : IdempotentDimension R} {A B C S T U V : R}

structure GraphPair (d : IdempotentDimension R) (A B S T : R) where
  x : R
  y : R
  aa : A * A = A
  bb : B * B = B
  ab : A * B = 0
  ba : B * A = 0
  dim : d.dim A = d.dim B
  dim_neg : d.dim A = d.dim S
  dim_pos : d.dim A = d.dim T
  pos : IsGraphIdempotent A B T x y
  neg : IsGraphIdempotent A B S (-x) (-y)

theorem ConditionalSquare.graphPair [Algebra ℂ R] {K D E F G H I J : R}
    (h : Incidence.ConditionalSquare K A B C D E F G H I J) (d : IdempotentDimension R)
    (ha : A * A = A) (hb : B * B = B) (hab : A * B = 0) (hba : B * A = 0)
    (hs : S + S = K - F) : Nonempty (GraphPair d A B S (A + B - S)) := by
  obtain ⟨_, _, h₁, h₂, h₃, hp, hn⟩ := h.dimensions d ha hb hab hba hs
  rw [neg_mul, neg_mul] at hn
  exact ⟨⟨_, _, ha, hb, hab, hba, h₁, h₂, h₃, hp, hn⟩⟩

namespace GraphPair

variable (f : GraphPair d A B S T) (g : GraphPair d A C U V)

def axes (hbc : B * C = 0) (hcb : C * B = 0) : Axes R A where
  x := A
  y := f.y
  z := g.y
  a := A
  b := f.x
  c := g.x
  xk := f.aa
  yk := f.pos.inverse_right
  zk := g.pos.inverse_right
  ax := f.aa
  ay := by rw [← f.pos.inverse_left, ← mul_assoc, f.ab, zero_mul]
  az := by rw [← g.pos.inverse_left, ← mul_assoc, g.ab, zero_mul]
  bx := by rw [← f.pos.right, mul_assoc, f.ba, mul_zero]
  by' := f.pos.mul
  bz := by rw [← f.pos.right, ← g.pos.inverse_left, mul_assoc, ← mul_assoc B,
    hbc, zero_mul, mul_zero]
  cx := by rw [← g.pos.right, mul_assoc, g.ba, mul_zero]
  cy := by rw [← g.pos.right, ← f.pos.inverse_left, mul_assoc, ← mul_assoc C,
    hcb, zero_mul, mul_zero]
  cz := g.pos.mul

theorem total (hbc : B * C = 0) (hcb : C * B = 0) :
    (f.axes g hbc hcb).total = A + B + C := by
  simp only [Axes.total, axes, f.aa, f.pos.inverse_mul, g.pos.inverse_mul]

theorem normalize [Algebra ℂ R] (b : Bool) :
    IsPair (if b then T else S) (A - Axes.signed b f.y) (A - Axes.signed b f.x) := by
  have he {P X Y : R} (h : IsGraphIdempotent A B P X Y) : IsPair P (A + Y) (A + X) := by
    have hh := h.pair f.bb f.ba f.ab
    have hx : (X + B) * Y = A + Y := by rw [add_mul, h.mul, h.inverse_left]
    have hy : X * (Y + B) = A + X := by rw [mul_add, h.mul, h.right]
    constructor
    · rw [← hx, ← mul_assoc, hh.column]
    · rw [← hy, mul_assoc, hh.row]
  cases b
  · simpa [Axes.signed, sub_eq_add_neg] using he f.neg
  · simpa [Axes.signed] using he f.pos

end GraphPair

end B0189.Incidence

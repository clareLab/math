module

public import B0189.Incidence.GraphPair
public import B0189.Incidence.ExceptionalPoint

@[expose] public section

namespace B0189.Incidence

open Axes

variable {R : Type} [Ring R] [Algebra ℂ R] {K A B C S T U V X : R}

structure Orthogonal (a b : R) : Prop where
  left : a * b = 0
  right : b * a = 0

omit [Algebra ℂ R] in
theorem dimension_of_pair {d : IdempotentDimension R} (f : GraphPair d A B S T)
    (b : Bool) : d.dim (if b then T else S) = d.dim A := by
  cases b
  · exact f.dim_neg.symm
  · exact f.dim_pos.symm

theorem graph_obstruction (d : IdempotentDimension R)
    (left : ∀ a b, d.dim (a * b) ≤ d.dim a) (right : ∀ a b, d.dim (a * b) ≤ d.dim b)
    (f : FourCoordinates R K) (hd : d.dim 1 = 5 * d.dim K) (hK : 0 < d.dim K)
    (g : GraphPair d A B S T) (j : GraphPair d A C U V)
    (hbc : Orthogonal B C) (htot : A + B + C = K)
    (P Z : Fin 4 → R) (hp : ∀ i, IsCoordinate K (P i))
    (hi : ∀ i, P i * P i = P i)
    (hdim : ∀ i, d.dim (P i) = d.dim (if secondSign i then T else S))
    (hs : ∀ i, Orthogonal (if secondSign i then T else S) (P i))
    (ht : ∀ i, Orthogonal (if thirdSign i then V else U) (P i))
    (hz : ∀ i, IsPoint d K (Z i))
    (k : Fin 4 → Fin 4) (hk : ∀ i, i ≠ k i)
    (W : R) (hw : IsCoordinate K W) (hw' : W * W + K = (6 : ℂ) • W)
    (hc : ∀ i l, l ≠ k i → (f.y l -
      (if i = l then (2 : ℂ) • W - (13 : ℂ) • K else K) * f.y (k i)) * Z i = 0)
    (hr : ∀ i l, l ≠ k i → Z i * (f.x l - f.x (k i) *
      (if i = l then (-2 : ℂ) • W - K else K)) = 0)
    (hu : ∀ i, (P i * f.y (k i) + (K - P i) * f.p) * Z i = 0)
    (hv : ∀ i, Z i * (f.x (k i) * P i + f.e * (K - P i)) = 0)
    (hx : IsPoint d K X) (he : Orthogonal (f.e * f.p) X)
    (ho : ∀ i, Orthogonal X (Z i)) : False := by
  have hg := (g.total j hbc.left hbc.right).trans htot
  have he' : X * f.e = 0 := by
    calc
      X * f.e = X * (f.e * f.p) * f.e := by
        rw [mul_assoc, mul_assoc f.e, f.pe, f.ek]
      _ = 0 := by rw [he.right, zero_mul]
  have hq : f.p * X = 0 := by
    calc
      f.p * X = f.p * (f.e * f.p * X) := by
        rw [← mul_assoc, ← mul_assoc, f.pe, f.kp]
      _ = 0 := by rw [he.left, mul_zero]
  have h := f.exceptional_point (g.axes j hbc.left hbc.right) d left right hd hg P Z hp
    (fun i => ⟨hi i, (hdim i).trans (dimension_of_pair g _)⟩)
    (fun i => ⟨_, _, g.normalize (secondSign i), j.normalize (thirdSign i),
      (hs i).left, (ht i).left, (hs i).right, (ht i).right⟩)
    hz k hk W hw hw' hc hr hu hv hx.idempotent he' hq
    (fun i => (ho i).left) (fun i => (ho i).right)
  rw [hx.dimension] at h
  linarith

end B0189.Incidence

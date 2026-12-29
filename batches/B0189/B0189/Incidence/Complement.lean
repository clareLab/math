module

public import B0189.Incidence.Equations
public import B0189.Incidence.Transport

@[expose] public section

namespace B0189.Incidence

open MulOpposite

variable {R : Type} [Ring R] {K P Q O M X Y X' Y' U V : R}
  {d : IdempotentDimension R} {f : Axes R K}

theorem IsCoordinate.sub (hx : IsCoordinate K X) (hy : IsCoordinate K Y) :
    IsCoordinate K (X - Y) :=
  ⟨by rw [mul_sub, hx.left, hy.left], by rw [sub_mul, hx.right, hy.right]⟩

namespace Axes

theorem at_infinity (f : Axes R K) (h : f.Collinear d f.z (f.affine X Y) M)
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y) (hk : X + Y = K)
    (hm : IsPoint d K M) (hc : f.c * M = 0) : M * (f.x * X + f.y * Y) = f.x * X + f.y * Y := by
  have he : (f.a + f.b) * f.affine X Y = K := by
    rw [add_mul, f.first_affine hx, f.second_affine hy, hk]
  obtain ⟨u, v, huv⟩ := h.span f.zk (f.affine_mul hx hy) f.cz he
    (by rw [add_mul, f.az, f.bz, add_zero]) f.total_z f.total_affine
  have hl : (f.a + f.b) * (f.x * X + f.y * Y) = K := by
    rwa [affine, mul_add (f.a + f.b), add_mul f.a f.b f.z, f.az, f.bz, add_zero, add_zero] at he
  rw [← huv, mul_add, ← mul_assoc, ← mul_assoc, f.cz, f.third_affine] at hc
  have hz : f.z * u + f.z * v = 0 := by
    have hh := congrArg (fun a => f.z * a) hc
    rwa [mul_add, ← mul_assoc, ← mul_assoc, f.zk, mul_zero] at hh
  apply hm.contains (by rw [add_mul, mul_assoc, mul_assoc, hx.right, hy.right]) hl
  refine ⟨v, ?_⟩
  rw [← huv, affine, add_mul _ f.z, add_left_comm, hz, add_zero]

theorem Incident.complement (h : f.Incident d O Q M) (hf : f.Normalized)
    (ho : IsPair O f.z f.c) (hq : IsPair Q (f.affine X (K - X)) (f.row X' (K - X')))
    (hx : IsCoordinate K X) (hx' : IsCoordinate K X')
    (hm : IsPoint d K M) (hc : f.c * M = 0) (hz : M * f.z = 0) :
    IsPair M (f.x * X + f.y * (K - X)) (X' * f.a + (K - X') * f.b) := by
  have he (A : R) : A + (K - A) = K := by abel
  refine ⟨f.at_infinity (h.columns.of_product ho.column hq.column) hx (f.unit.sub hx)
    (he X) hm hc, ?_⟩
  apply op_injective
  exact (f.dual hf).at_infinity
    ((h.rows hf).of_product (congrArg op ho.row) (congrArg op hq.row))
    hx'.opposite (f.unit.sub hx').opposite (congrArg op (he X')) hm.opposite (congrArg op hz)

theorem Incident.transport (h : f.Incident d P Q M) (hf : f.Normalized)
    (hp : IsPair P (f.x * X + f.y * Y) (X' * f.a + Y' * f.b))
    (hq : IsPair Q (f.x - f.z) (f.a - f.c))
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hx' : IsCoordinate K X') (hy' : IsCoordinate K Y')
    (hu : U * (f.x * X + f.y * Y) = K) (hv : (X' * f.a + Y' * f.b) * V = K)
    (hm : IsPoint d K M) (ha : f.a * M = 0) (hx0 : M * f.x = 0) :
    IsPair M (f.z * X + f.y * Y) (X' * f.c + Y' * f.b) := by
  constructor
  · obtain ⟨_, hn, h1, h2, h3⟩ := (h.columns.of_product hp.column hq.column).line
    exact f.transport_pair hn hm hx hy hu h.left ha h1 h2 h3
  · apply op_injective
    obtain ⟨_, hn, h1, h2, h3⟩ :=
      ((h.rows hf).of_product (congrArg op hp.row) (congrArg op hq.row)).line
    exact (f.dual hf).transport_pair hn hm.opposite hx'.opposite hy'.opposite
      (U := op V) (congrArg op hv) (congrArg op h.right) (congrArg op hx0) h1 h2 h3

end Axes

end B0189.Incidence

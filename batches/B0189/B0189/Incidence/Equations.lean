module

public import B0189.Incidence.Dual

@[expose] public section

namespace B0189.Incidence.Axes

open MulOpposite

variable {R : Type} [Ring R] {K P Q H V D J M X Y X' Y' : R}
  {d : IdempotentDimension R} {f : Axes R K}

theorem Incident.change_axis (h : f.Incident d D Q M) (hf : f.Normalized)
    (hd : IsPair D (f.direction K) (f.rowDirection K))
    (hq : IsPair Q (f.affine Y 0) (f.row Y' 0))
    (hy : IsCoordinate K Y) (hy' : IsCoordinate K Y')
    (hm : IsPoint d K M) (ha : f.a * M = 0) (hx : M * f.x = 0) :
    IsPair M (f.affine 0 Y) (f.row 0 Y') := by
  refine ⟨f.change_axis hy hm (h.columns.of_product hd.column hq.column) ha, ?_⟩
  apply op_injective
  exact (f.dual hf).change_axis hy'.opposite hm.opposite
    ((h.rows hf).of_product (congrArg op hd.row) (congrArg op hq.row)) (congrArg op hx)

theorem Incident.direction (h : f.Incident d P J M) (hf : f.Normalized)
    (hp : IsPair P (f.affine X 0) (f.row X' 0)) (hj : IsPair J (f.affine 0 K) (f.row 0 K))
    (hx : IsCoordinate K X) (hx' : IsCoordinate K X')
    (hm : IsPoint d K M) (hc : f.c * M = 0) (hz : M * f.z = 0) :
    IsPair M (f.direction X) (f.rowDirection X') := by
  refine ⟨f.direction_of_collinear hx hm (h.columns.of_product hp.column hj.column) hc, ?_⟩
  apply op_injective
  exact (f.dual hf).direction_of_collinear hx'.opposite hm.opposite
    ((h.rows hf).of_product (congrArg op hp.row) (congrArg op hj.row)) (congrArg op hz)

theorem Incident.intersection (h : f.Incident d P V M) (k : f.Incident d Q H M)
    (hf : f.Normalized) (hv : IsPair V f.y f.b) (hh : IsPair H f.x f.a)
    (hp : IsPair P (f.affine X 0) (f.row X' 0)) (hq : IsPair Q (f.affine 0 Y) (f.row 0 Y'))
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hx' : IsCoordinate K X') (hy' : IsCoordinate K Y') (hm : IsPoint d K M) :
    IsPair M (f.affine X Y) (f.row X' Y') := by
  refine ⟨f.intersection hx hy hm (h.columns.of_product hp.column hv.column)
    (k.columns.of_product hq.column hh.column), ?_⟩
  apply op_injective
  exact (f.dual hf).intersection hx'.opposite hy'.opposite hm.opposite
    ((h.rows hf).of_product (congrArg op hp.row) (congrArg op hv.row))
    ((k.rows hf).of_product (congrArg op hq.row) (congrArg op hh.row))

theorem Incident.eq (h : f.Incident d P V Q) (hf : f.Normalized) (hv : IsPair V f.y f.b)
    (hp : IsPair P (f.affine X 0) (f.row X' 0)) (hq : IsPair Q (f.affine Y 0) (f.row Y' 0))
    (hx : IsCoordinate K X) (hy : IsCoordinate K Y)
    (hx' : IsCoordinate K X') (hy' : IsCoordinate K Y') : X = Y ∧ X' = Y' := by
  refine ⟨f.eq_of_collinear hx hy (h.columns.of_product hp.column hv.column) hq.column, ?_⟩
  apply op_injective
  exact (f.dual hf).eq_of_collinear hx'.opposite hy'.opposite
    ((h.rows hf).of_product (congrArg op hp.row) (congrArg op hv.row)) (congrArg op hq.row)

end B0189.Incidence.Axes

module

public import B0193.Arithmetic.RectangularPrimes
public import B0193.Arithmetic.PlaneValuations

public section

open scoped Pointwise

namespace B0193

theorem rectangular_valuations : Statements.RectangularValuations := by
  intro p hp K Ω _ _ _ _ _ q cq sq P hP G J x hx hn m n hm f E v s
  let C := Multiplicative (PadicInt p)
  let : T2Space C := inferInstanceAs (T2Space (PadicInt p))
  have hc (I : Subgroup G) (hi : IsClosed (I : Set G)) :
      IsClosed (I.map q : Set (PadicPlane p)) := (hi.isCompact.image cq).isClosed
  obtain ⟨hi, hj, hle, _⟩ := absolute_inertia K Ω P
  have hv := (plane_valuations p _ (hc _ hi) x hx hn).1
  have hd := (plane_valuations p _ (hc _ hj) x (Subgroup.map_mono hle hx) hn).2
  obtain ⟨ha, hb, hdiv, hu⟩ := rectangular_primes p K Ω q cq sq P _ hv m n hm
  exact ⟨ha, hb, hdiv, fun y hy h => hu _ (hd y hy h)⟩

end B0193

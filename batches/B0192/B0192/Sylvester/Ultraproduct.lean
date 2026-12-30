module

public import B0192.Sylvester.Approximation
public import B0192.Sylvester.RowPartition
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose] public section

noncomputable section

namespace B0192

open Filter Matrix

variable {I : Type*} (l : Ultrafilter I) (D : I → Type*) [∀ i, DivisionRing (D i)]

theorem reducedProduct_zero_ne_one : (0 : ReducedProduct l D) ≠ 1 := by
  intro h
  rw [← map_zero (reducedMap l D), ← map_one (reducedMap l D), reducedMap_eq] at h
  obtain ⟨i, hi⟩ := h.exists
  exact zero_ne_one (α := D i) hi

theorem exists_mul_eq_one_of_reducedProduct {x : ReducedProduct l D} (h : x ≠ 0) :
    ∃ y, x * y = 1 := by
  obtain ⟨a, rfl⟩ := reducedMap_surjective l D x
  rw [← map_zero (reducedMap l D), Ne, reducedMap_eq, ← Ultrafilter.eventually_not] at h
  refine ⟨reducedMap l D (fun i => (a i)⁻¹), ?_⟩
  rw [← map_mul, ← map_one (reducedMap l D), reducedMap_eq]
  exact h.mono fun i hi => mul_inv_cancel₀ (show a i ≠ 0 from hi)

open Classical in
def reducedInverse (x : ReducedProduct l D) : ReducedProduct l D :=
  if h : x ≠ 0 then (exists_mul_eq_one_of_reducedProduct l D h).choose else 0

@[instance_reducible]
def ultraproductDivisionRing : DivisionRing (ReducedProduct l D) where
  __ := (inferInstance : Ring (ReducedProduct l D))
  inv := reducedInverse l D
  exists_pair_ne := ⟨0, 1, reducedProduct_zero_ne_one l D⟩
  mul_inv_cancel x hx := by
    change x * reducedInverse l D x = _
    rw [reducedInverse, dite_eq_left hx]
    exact (exists_mul_eq_one_of_reducedProduct l D hx).choose_spec
  inv_zero := by
    change reducedInverse l D 0 = _
    simp [reducedInverse]
  nnqsmul := _
  qsmul := _

theorem eventually_columnRank_eq {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β (∀ i, D i)) :
    let _ := ultraproductDivisionRing l D
    ∀ᶠ i in l, columnRank (A.map (Pi.evalRingHom D i)) =
      columnRank (A.map (reducedMap l D)) := by
  classical
  let _ := ultraproductDivisionRing l D
  let B := A.map (reducedMap l D)
  obtain ⟨P, _, C, Y, _, hp, hc⟩ := exists_factorization B
  obtain ⟨C', hC⟩ := exists_matrix_lift C
  obtain ⟨Y', hY⟩ := exists_matrix_lift Y
  have he : (C' * A * Y').map (reducedMap l D) =
      (1 : Matrix (Fin (columnRank B)) _ (∀ i, D i)).map (reducedMap l D) := by
    rw [Matrix.map_mul, Matrix.map_mul, hC, hY, Matrix.mul_assoc,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact (congrArg (C * ·) hp.symm).trans hc
  filter_upwards [eventually_matrix_eq he,
    eventually_innerRank_le (l := (l : Filter I)) (A := A)] with i hi hb
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hi
  rw [← columnRank_eq_innerRank] at hb
  refine le_antisymm (hb.trans_eq (columnRank_eq_innerRank B).symm) ?_
  have h := (columnRank_mul_le_left _ (Y'.map (Pi.evalRingHom D i))).trans
    (columnRank_mul_le_right (C'.map (Pi.evalRingHom D i)) (A.map (Pi.evalRingHom D i)))
  rw [hi, columnRank_one, Fintype.card_fin] at h
  exact h

end B0192

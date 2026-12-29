module

public import B0176.Series.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Algebra.Ring.Opposite

@[expose] public section

noncomputable section

namespace B0176

namespace Series

universe u w

variable {B : Type u} {X : Type w}

section Ring

variable [Ring B]

def constantCoeff : Series B X →+* B where
  toFun f := f.coeff []
  map_one' := by
    show (1 : Series B X).coeff [] = 1
    rw [coeff_one]
    exact ite_eq_left rfl
  map_mul' f g := by
    show (f * g).coeff [] = f.coeff [] * g.coeff []
    rw [coeff_mul]
    simp
  map_zero' := rfl
  map_add' _ _ := rfl

theorem constantCoeff_apply (f : Series B X) : constantCoeff f = f.coeff [] := rfl

theorem constantCoeff_C (b : B) : constantCoeff (C b : Series B X) = b := by
  rw [constantCoeff_apply, coeff_C]
  exact ite_eq_left rfl

end Ring

def reverseCoeff (f : Series B X) : Series B X := ⟨fun w => f.coeff w.reverse⟩

theorem reverseCoeff_reverseCoeff (f : Series B X) : reverseCoeff (reverseCoeff f) = f := by
  ext w
  show f.coeff w.reverse.reverse = f.coeff w
  rw [List.reverse_reverse]

section CommRing

variable [CommRing B]

theorem reverseCoeff_mul (f g : Series B X) :
    reverseCoeff (f * g) = reverseCoeff g * reverseCoeff f := by
  ext w
  show (f * g).coeff w.reverse = (reverseCoeff g * reverseCoeff f).coeff w
  rw [coeff_mul, coeff_mul, List.length_reverse,
    ← Finset.sum_range_reflect (fun i => f.coeff (w.reverse.take i) * g.coeff (w.reverse.drop i))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have e : w.length - (w.length + 1 - 1 - i) = i := by omega
  show f.coeff (w.reverse.take (w.length + 1 - 1 - i)) *
      g.coeff (w.reverse.drop (w.length + 1 - 1 - i)) =
    g.coeff (w.take i).reverse * f.coeff (w.drop i).reverse
  rw [List.take_reverse, List.drop_reverse, e]
  exact mul_comm _ _

def reverse : Series B X ≃+* (Series B X)ᵐᵒᵖ where
  toFun f := MulOpposite.op (reverseCoeff f)
  invFun f := reverseCoeff (MulOpposite.unop f)
  left_inv f := by
    show reverseCoeff (MulOpposite.unop (MulOpposite.op (reverseCoeff f))) = f
    rw [MulOpposite.unop_op, reverseCoeff_reverseCoeff]
  right_inv f := by
    show MulOpposite.op (reverseCoeff (reverseCoeff (MulOpposite.unop f))) = f
    rw [reverseCoeff_reverseCoeff, MulOpposite.op_unop]
  map_mul' f g := by
    show MulOpposite.op (reverseCoeff (f * g)) =
      MulOpposite.op (reverseCoeff f) * MulOpposite.op (reverseCoeff g)
    rw [reverseCoeff_mul, MulOpposite.op_mul]
  map_add' _ _ := rfl

def toPowerSeries : Series B Unit ≃+* PowerSeries B where
  toFun f := PowerSeries.mk fun n => f.coeff (List.replicate n ())
  invFun p := ⟨fun w => PowerSeries.coeff w.length p⟩
  left_inv f := by
    ext w
    show PowerSeries.coeff w.length (PowerSeries.mk fun n => f.coeff (List.replicate n ())) =
      f.coeff w
    simp only [PowerSeries.coeff_mk]
    congr 1
    exact (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩).symm
  right_inv p := by
    refine PowerSeries.ext fun n => ?_
    show PowerSeries.coeff n (PowerSeries.mk fun n =>
      PowerSeries.coeff (List.replicate n ()).length p) = PowerSeries.coeff n p
    simp only [PowerSeries.coeff_mk, List.length_replicate]
  map_mul' f g := by
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, List.length_replicate]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by have := Finset.mem_range.mp hi; omega
    rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hi']
  map_add' f g := by
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mk, map_add, coeff_add]

end CommRing

end Series

end B0176

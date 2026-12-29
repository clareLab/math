module

public import B0176.Series.Basic
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.End

@[expose] public section

open B0176 B0176.Series

noncomputable section

namespace B0183.Series

open MulOpposite

universe u

variable {D : Type u} [DivisionRing D] {m : ℕ}

def coefficients (m : ℕ) (f : Series D Unit) : Fin m → Dᵐᵒᵖ :=
  fun i => op (f.coeff (List.replicate i.val ()))

def polynomialOfCoefficients (x : Fin m → Dᵐᵒᵖ) : Series D Unit :=
  ⟨fun w => if h : w.length < m then unop (x ⟨w.length, h⟩) else 0⟩

theorem coefficients_polynomialOfCoefficients (x : Fin m → Dᵐᵒᵖ) :
    coefficients m (polynomialOfCoefficients x) = x := by
  funext i
  simp [coefficients, polynomialOfCoefficients]

omit [DivisionRing D] in
theorem coeff_eq_of_coefficients_eq {f g : Series D Unit}
    (h : coefficients m f = coefficients m g) (w : List Unit) (hw : w.length < m) :
    f.coeff w = g.coeff w := by
  have he : w = List.replicate w.length () :=
    List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => Subsingleton.elim _ _⟩
  rw [he]
  exact op_injective (congrFun h ⟨w.length, hw⟩)

theorem coefficients_mul_congr {f g : Series D Unit}
    (h : coefficients m f = coefficients m g) (a : Series D Unit) :
    coefficients m (a * f) = coefficients m (a * g) := by
  funext i
  refine congrArg op ?_
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun j _ => congrArg _ (coeff_eq_of_coefficients_eq h _ ?_)
  rw [List.length_drop, List.length_replicate]
  omega

theorem coefficients_add (f g : Series D Unit) :
    coefficients m (f + g) = coefficients m f + coefficients m g := rfl

theorem coefficients_mul_C (f : Series D Unit) (d : Dᵐᵒᵖ) :
    coefficients m (f * C (unop d)) = d • coefficients m f := by
  funext i
  simp only [coefficients, coeff_mul_C, op_mul, op_unop, Pi.smul_apply, smul_eq_mul]

def truncatedAction (m : ℕ) : Series D Unit →+* Module.End Dᵐᵒᵖ (Fin m → Dᵐᵒᵖ) where
  toFun f :=
    { toFun := fun x => coefficients m (f * polynomialOfCoefficients x)
      map_add' := fun x y => by
        rw [← coefficients_add, ← mul_add]
        apply coefficients_mul_congr
        rw [coefficients_add, coefficients_polynomialOfCoefficients,
          coefficients_polynomialOfCoefficients, coefficients_polynomialOfCoefficients]
      map_smul' := fun d x => by
        rw [RingHom.id_apply, ← coefficients_mul_C, mul_assoc]
        apply coefficients_mul_congr
        rw [coefficients_mul_C, coefficients_polynomialOfCoefficients,
          coefficients_polynomialOfCoefficients] }
  map_zero' := by
    apply LinearMap.ext
    intro x
    change coefficients m ((0 : Series D Unit) * _) = _
    rw [zero_mul]
    rfl
  map_one' := by
    apply LinearMap.ext
    intro x
    change coefficients m ((1 : Series D Unit) * polynomialOfCoefficients x) = x
    rw [one_mul, coefficients_polynomialOfCoefficients]
  map_add' f g := by
    apply LinearMap.ext
    intro x
    change coefficients m ((f + g) * polynomialOfCoefficients x) = _
    rw [add_mul]
    rfl
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    change coefficients m (f * g * polynomialOfCoefficients x) =
      coefficients m (f * polynomialOfCoefficients
        (coefficients m (g * polynomialOfCoefficients x)))
    rw [mul_assoc]
    apply coefficients_mul_congr
    rw [coefficients_polynomialOfCoefficients]

theorem truncatedAction_apply (f : Series D Unit) (x : Fin m → Dᵐᵒᵖ) :
    truncatedAction m f x = coefficients m (f * polynomialOfCoefficients x) := rfl

theorem truncatedAction_eq_zero (f : Series D Unit)
    (hf : ∀ w : List Unit, w.length < m → f.coeff w = 0) : truncatedAction m f = 0 := by
  apply LinearMap.ext
  intro x
  funext i
  rw [truncatedAction_apply]
  change op ((f * polynomialOfCoefficients x).coeff (List.replicate i.val ())) = _
  rw [coeff_mul, Finset.sum_eq_zero]
  · rfl
  intro j hj
  rw [hf _ (by rw [List.length_take, List.length_replicate]; omega), zero_mul]

def monomial (D : Type u) [DivisionRing D] (d : ℕ) : Series D Unit :=
  ⟨fun w => if w.length = d then 1 else 0⟩

theorem truncatedAction_monomial (d : ℕ) (x : Fin m → Dᵐᵒᵖ) (i : Fin (m - d)) :
    truncatedAction m (monomial D d) x ⟨i.val + d, by omega⟩ = x ⟨i.val, by omega⟩ := by
  rw [truncatedAction_apply]
  unfold coefficients
  rw [coeff_mul, List.length_replicate, Finset.sum_eq_single d]
  · simp [monomial, polynomialOfCoefficients,
      show i.val < m by omega]
  · intro j hj hjd
    have hj' : j ≤ i.val + d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    simp [monomial, min_eq_left hj', hjd]
  · intro h
    exfalso
    apply h
    exact Finset.mem_range.mpr (show d < i.val + d + 1 by omega)

theorem truncatedAction_monomial_surjective (D : Type u) [DivisionRing D] (m d : ℕ) :
    Function.Surjective fun x : Fin m → Dᵐᵒᵖ => fun i : Fin (m - d) =>
      truncatedAction m (monomial D d) x ⟨i.val + d, by omega⟩ := by
  intro y
  let x : Fin m → Dᵐᵒᵖ := fun i => if h : i.val < m - d then y ⟨i.val, h⟩ else 0
  refine ⟨x, funext fun i => ?_⟩
  exact (truncatedAction_monomial d x i).trans (by simp [x])

end B0183.Series

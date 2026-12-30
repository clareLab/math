module

public import B0192.Tree.Congruence
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0192

namespace IntegralMatrix

open scoped Pointwise

abbrev GL₂ := (Matrix (Fin 2) (Fin 2) ℤ)ˣ

def shearProduct (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1 + a * c, a - b - a * c * b; c, 1 - c * b]

theorem shearProduct_mul (a b c : ℤ) :
    shearProduct a b c * shearProduct b a (-c) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shearProduct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def shearUnit (a b c : ℤ) : GL₂ where
  val := shearProduct a b c
  inv := shearProduct b a (-c)
  val_inv := shearProduct_mul a b c
  inv_val := by simpa using shearProduct_mul b a (-c)

def cone (a : ℤ) : Set GL₂ :=
  {v | |v.val 0 0 - a * v.val 1 0| < |v.val 1 0|}

theorem cone_nonempty (a : ℤ) : (cone a).Nonempty := by
  refine ⟨shearUnit (a - 1) 0 1, ?_⟩
  simp [cone, shearUnit, shearProduct]

theorem cone_disjoint {a b : ℤ} (h : 2 ≤ |a - b|) :
    Disjoint (cone a) (cone b) := by
  apply Set.disjoint_left.mpr
  intro v ha hb
  let x := v.val 0 0
  let y := v.val 1 0
  change |x - a * y| < |y| at ha
  change |x - b * y| < |y| at hb
  have he := abs_sub_le (x - b * y) 0 (x - a * y)
  rw [sub_zero, zero_sub, abs_neg] at he
  rw [show x - b * y - (x - a * y) = (a - b) * y by ring, abs_mul] at he
  linarith [mul_le_mul_of_nonneg_right h (abs_nonneg y)]

theorem shearUnit_cone {a b c : ℤ} (hc : 3 ≤ |c|) :
    shearUnit a b c • (cone b)ᶜ ⊆ cone a := by
  rintro _ ⟨v, hv, rfl⟩
  let x := v.val 0 0
  let y := v.val 1 0
  let t := x - b * y
  have hy : |y| ≤ |t| := le_of_not_gt hv
  have ht : 0 < |t| := by
    by_contra! h
    have ey := abs_nonpos_iff.mp (hy.trans h)
    have ex := abs_nonpos_iff.mp h
    change x - b * y = 0 at ex
    rw [ey, mul_zero, sub_zero] at ex
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) v.inv_val
    change v.val 0 0 = 0 at ex
    change v.val 1 0 = 0 at ey
    simp [Matrix.mul_apply, Fin.sum_univ_two, ex, ey] at he
  have he := abs_sub_le (c * t + y) 0 y
  rw [sub_zero, zero_sub, abs_neg] at he
  rw [add_sub_cancel_right, abs_mul] at he
  have hh : |t| < |c * t + y| := by
    linarith [mul_le_mul_of_nonneg_right hc ht.le]
  change |(shearProduct a b c * v.val) 0 0 - a * (shearProduct a b c * v.val) 1 0| <
    |(shearProduct a b c * v.val) 1 0|
  have e₁ : (shearProduct a b c * v.val) 1 0 = c * t + y := by
    simp [shearProduct, Matrix.mul_apply, Fin.sum_univ_two, t, x, y]
    ring
  have e₂ : (shearProduct a b c * v.val) 0 0 - a * (c * t + y) = t := by
    simp [shearProduct, Matrix.mul_apply, Fin.sum_univ_two, t, x, y]
    ring
  rwa [e₁, e₂]

def center (n i : ℕ) : ℤ := 2 * n * i

theorem center_separated {n i j : ℕ} (hn : 0 < n) (h : i ≠ j) :
    2 ≤ |center n i - center n j| := by
  have he : 1 ≤ |(i : ℤ) - j| := by
    have hp := abs_pos.mpr (sub_ne_zero.mpr (show (i : ℤ) ≠ j by omega))
    omega
  rw [center, center, ← mul_sub, abs_mul]
  have h' : 2 ≤ |2 * (n : ℤ)| := le_trans (by omega) (le_abs_self _)
  exact (show (2 : ℤ) ≤ 2 * 1 by omega).trans
    (mul_le_mul h' he (by decide) (abs_nonneg _))

def generator (n i : ℕ) : GL₂ :=
  shearUnit (center n (2 * i)) (center n (2 * i + 1)) (3 * n)

theorem injective_lift_generator {n : ℕ} (hn : 0 < n) :
    Function.Injective (FreeGroup.lift (generator n)) := by
  have hc : 3 ≤ |3 * (n : ℤ)| := le_trans (by omega) (le_abs_self _)
  apply FreeGroup.injective_lift_of_ping_pong (generator n)
    (fun i => cone (center n (2 * i))) (fun i => cone (center n (2 * i + 1)))
  · exact fun _ => cone_nonempty _
  · exact fun i j h => cone_disjoint (center_separated hn (by omega))
  · exact fun i j h => cone_disjoint (center_separated hn (by omega))
  · exact fun i j => cone_disjoint (center_separated hn (by omega))
  · exact fun _ => shearUnit_cone hc
  · intro i
    have hi : (generator n i)⁻¹ =
        shearUnit (center n (2 * i + 1)) (center n (2 * i)) (-(3 * n)) := Units.ext rfl
    change (generator n i)⁻¹ • (cone (center n (2 * i)))ᶜ ⊆ cone (center n (2 * i + 1))
    rw [hi]
    exact shearUnit_cone (by rwa [abs_neg])

theorem reduceUnit_generator (n i : ℕ) : reduceUnit n (generator n i) = 1 := by
  apply Units.ext
  change reduction n (shearProduct _ _ _) = 1
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [reduction, shearProduct, center]

theorem reduceUnit_lift_generator (n : ℕ) (w : FreeGroup ℕ) :
    reduceUnit n (FreeGroup.lift (generator n) w) = 1 := by
  induction w with
  | one => rw [map_one, map_one]
  | of i => rw [FreeGroup.lift_apply_of, reduceUnit_generator]
  | inv_of _ h => rw [map_inv, map_inv, h, inv_one]
  | mul _ _ h h' => rw [map_mul, map_mul, h, h', mul_one]

end IntegralMatrix

end B0192

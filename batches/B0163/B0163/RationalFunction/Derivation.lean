module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace B0163

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

noncomputable def fractionDerivation (d : A → A) (x : K) : K :=
  (algebraMap A K (d (IsFractionRing.div_surjective (A := A) x).choose) *
      algebraMap A K (IsFractionRing.div_surjective (A := A) x).choose_spec.choose -
    algebraMap A K (IsFractionRing.div_surjective (A := A) x).choose *
      algebraMap A K (d (IsFractionRing.div_surjective (A := A) x).choose_spec.choose)) /
    algebraMap A K (IsFractionRing.div_surjective (A := A) x).choose_spec.choose ^ 2

variable {d : A → A} (hadd : ∀ a b, d (a + b) = d a + d b)
  (hmul : ∀ a b, d (a * b) = a * d b + b * d a)

include hmul in
theorem fractionDerivation_div (a s : A) (hs : s ≠ 0) :
    fractionDerivation (K := K) d (algebraMap A K a / algebraMap A K s) =
      (algebraMap A K (d a) * algebraMap A K s - algebraMap A K a * algebraMap A K (d s)) /
        algebraMap A K s ^ 2 := by
  set x := algebraMap A K a / algebraMap A K s with hx
  obtain ⟨hs0, hx0⟩ := (IsFractionRing.div_surjective (A := A) x).choose_spec.choose_spec
  set a0 := (IsFractionRing.div_surjective (A := A) x).choose with ha0
  set s0 := (IsFractionRing.div_surjective (A := A) x).choose_spec.choose with hs0'
  have hinj := IsFractionRing.injective A K
  have hs0ne : s0 ≠ 0 := nonZeroDivisors.ne_zero hs0
  have hsK : algebraMap A K s ≠ 0 := fun h => hs (hinj (by rw [h, map_zero]))
  have hs0K : algebraMap A K s0 ≠ 0 := fun h => hs0ne (hinj (by rw [h, map_zero]))
  have h1 : a * s0 = a0 * s := by
    apply hinj
    rw [hx] at hx0
    rw [div_eq_div_iff hs0K hsK] at hx0
    simp only [map_mul]
    exact hx0.symm
  have hE : d a0 * s + a0 * d s = d a * s0 + a * d s0 := by
    have := congrArg d h1
    rw [hmul, hmul] at this
    linear_combination -this
  have key : (d a0 * s0 - a0 * d s0) * s ^ 2 = (d a * s - a * d s) * s0 ^ 2 := by
    linear_combination (s0 * s) * hE + (d s0 * s + d s * s0) * h1
  unfold fractionDerivation
  rw [div_eq_div_iff (pow_ne_zero 2 hs0K) (pow_ne_zero 2 hsK)]
  have := congrArg (algebraMap A K) key
  simp only [map_mul, map_sub, map_pow] at this
  exact this

include hmul in
omit [IsDomain A] in
theorem map_one_eq_zero : d 1 = 0 := by
  have := hmul 1 1
  simp only [one_mul, mul_one] at this
  linear_combination -this

include hadd hmul in
theorem fractionDerivation_add (x y : K) :
    fractionDerivation d (x + y) = fractionDerivation d x + fractionDerivation d y := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := A) y
  have hs' := nonZeroDivisors.ne_zero hs
  have ht' := nonZeroDivisors.ne_zero ht
  have hinj := IsFractionRing.injective A K
  have hsK : algebraMap A K s ≠ 0 := fun h => hs' (hinj (by rw [h, map_zero]))
  have htK : algebraMap A K t ≠ 0 := fun h => ht' (hinj (by rw [h, map_zero]))
  have e : algebraMap A K a / algebraMap A K s + algebraMap A K b / algebraMap A K t =
      algebraMap A K (a * t + b * s) / algebraMap A K (s * t) := by
    simp only [map_add, map_mul]
    field_simp
  rw [e, fractionDerivation_div hmul _ _ (mul_ne_zero hs' ht'), fractionDerivation_div hmul _ _ hs',
    fractionDerivation_div hmul _ _ ht', hadd, hmul, hmul, hmul]
  simp only [map_add, map_mul]
  field_simp
  ring

include hmul in
theorem fractionDerivation_mul (x y : K) :
    fractionDerivation d (x * y) = x * fractionDerivation d y + y * fractionDerivation d x := by
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  obtain ⟨b, t, ht, rfl⟩ := IsFractionRing.div_surjective (A := A) y
  have hs' := nonZeroDivisors.ne_zero hs
  have ht' := nonZeroDivisors.ne_zero ht
  have hinj := IsFractionRing.injective A K
  have hsK : algebraMap A K s ≠ 0 := fun h => hs' (hinj (by rw [h, map_zero]))
  have htK : algebraMap A K t ≠ 0 := fun h => ht' (hinj (by rw [h, map_zero]))
  have e : algebraMap A K a / algebraMap A K s * (algebraMap A K b / algebraMap A K t) =
      algebraMap A K (a * b) / algebraMap A K (s * t) := by
    simp only [map_mul]
    field_simp
  rw [e, fractionDerivation_div hmul _ _ (mul_ne_zero hs' ht'), fractionDerivation_div hmul _ _ hs',
    fractionDerivation_div hmul _ _ ht', hmul, hmul]
  simp only [map_add, map_mul]
  field_simp
  ring

include hmul in
theorem fractionDerivation_algebraMap (a : A) :
    fractionDerivation d (algebraMap A K a) = algebraMap A K (d a) := by
  have e : algebraMap A K a = algebraMap A K a / algebraMap A K 1 := by simp
  rw [e, fractionDerivation_div hmul _ _ one_ne_zero, map_one_eq_zero hmul]
  simp

include hadd hmul in
theorem fractionDerivation_zero : fractionDerivation (K := K) d 0 = 0 := by
  have := fractionDerivation_add (K := K) hadd hmul 0 0
  simp only [add_zero] at this
  linear_combination -this

noncomputable def fractionDerivationHom : K →+ K :=
  AddMonoidHom.mk' (fractionDerivation d) (fractionDerivation_add hadd hmul)

theorem fractionDerivationHom_apply (x : K) :
    fractionDerivationHom hadd hmul x = fractionDerivation d x :=
  rfl

include hadd hmul in
theorem fractionDerivation_matrix_mul {m n o : Type*} [Fintype n] (M : Matrix m n K)
    (N : Matrix n o K) :
    (M * N).map (fractionDerivation d) =
      M.map (fractionDerivation d) * N + M * N.map (fractionDerivation d) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← fractionDerivationHom_apply hadd hmul, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [fractionDerivationHom_apply, fractionDerivation_mul hmul]
  ring

include hadd hmul in
theorem fractionDerivation_matrix_add {m n : Type*} (M N : Matrix m n K) :
    (M + N).map (fractionDerivation d) =
      M.map (fractionDerivation d) + N.map (fractionDerivation d) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, fractionDerivation_add hadd hmul]

include hadd hmul in
theorem fractionDerivation_matrix_sub {m n : Type*} (M N : Matrix m n K) :
    (M - N).map (fractionDerivation d) =
      M.map (fractionDerivation d) - N.map (fractionDerivation d) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply]
  rw [← fractionDerivationHom_apply hadd hmul, map_sub]
  rfl

end B0163

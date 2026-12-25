module

public import B0118.SwapEnergy.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace B0118

open Finset

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}

def differenceVector (ψ : (V → Fin p) → ℂ) (g : Equiv.Perm V) : EuclideanSpace ℂ (V → Fin p) :=
  WithLp.toLp 2 fun c => ψ c - ψ (c ∘ g)

theorem norm_toLp_comp (φ : (V → Fin p) → ℂ) (g : Equiv.Perm V) :
    ‖(WithLp.toLp 2 (fun c => φ (c ∘ g)) : EuclideanSpace ℂ (V → Fin p))‖ =
      ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (V → Fin p))‖ := by
  have h : ‖(WithLp.toLp 2 (fun c => φ (c ∘ g)) : EuclideanSpace ℂ (V → Fin p))‖ ^ 2 =
      ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (V → Fin p))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact sum_comp_perm g (fun c => ‖φ c‖ ^ 2)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem normSq_sub_eq (a b : ℂ) :
    Complex.normSq (a - b) = 2 * (star a * (a - b)).re + Complex.normSq b - Complex.normSq a := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.sub_re, Complex.sub_im]
  ring

theorem norm_differenceVector_sq (ψ : (V → Fin p) → ℂ) (i j : V) :
    ‖differenceVector ψ (Equiv.swap i j)‖ ^ 2 = 2 * swapEnergy p ψ i j := by
  rw [differenceVector, EuclideanSpace.norm_sq_eq]
  simp only [Complex.sq_norm, normSq_sub_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_comp_perm (Equiv.swap i j) (fun c => Complex.normSq (ψ c)), swapEnergy, Complex.re_sum,
    Finset.mul_sum]
  ring

theorem swapEnergy_nonneg (ψ : (V → Fin p) → ℂ) (i j : V) : 0 ≤ swapEnergy p ψ i j := by
  have h := norm_differenceVector_sq ψ i j
  nlinarith [sq_nonneg ‖differenceVector ψ (Equiv.swap i j)‖]

theorem norm_differenceVector (ψ : (V → Fin p) → ℂ) (i j : V) :
    ‖differenceVector ψ (Equiv.swap i j)‖ = Real.sqrt 2 * Real.sqrt (swapEnergy p ψ i j) := by
  rw [← Real.sqrt_mul zero_le_two, ← norm_differenceVector_sq, Real.sqrt_sq (norm_nonneg _)]

omit [Fintype V] [DecidableEq V] in
theorem differenceVector_mul_mul (ψ : (V → Fin p) → ℂ) (a b : Equiv.Perm V) :
    differenceVector ψ (a * b * a) = differenceVector ψ a +
      WithLp.toLp 2 (fun c => (fun c' => ψ c' - ψ (c' ∘ b)) (c ∘ a)) +
      WithLp.toLp 2 (fun c => (fun c' => ψ c' - ψ (c' ∘ a)) (c ∘ (a * b))) := by
  rw [differenceVector, differenceVector, ← WithLp.toLp_add, ← WithLp.toLp_add]
  congr 1
  funext c
  simp only [Pi.add_apply, Equiv.Perm.coe_mul, Function.comp_assoc]
  ring

theorem norm_differenceVector_mul_mul_le (ψ : (V → Fin p) → ℂ) (a b : Equiv.Perm V) :
    ‖differenceVector ψ (a * b * a)‖ ≤
      2 * ‖differenceVector ψ a‖ + ‖differenceVector ψ b‖ := by
  rw [differenceVector_mul_mul]
  refine (norm_add₃_le).trans ?_
  rw [norm_toLp_comp (fun c' => ψ c' - ψ (c' ∘ b)) a,
    norm_toLp_comp (fun c' => ψ c' - ψ (c' ∘ a)) (a * b)]
  simp only [differenceVector]
  linarith

theorem sqrt_swapEnergy_le (ψ : (V → Fin p) → ℂ) {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) :
    Real.sqrt (swapEnergy p ψ x y) ≤
      2 * Real.sqrt (swapEnergy p ψ x z) + Real.sqrt (swapEnergy p ψ y z) := by
  have hc : Equiv.swap z x * Equiv.swap y z * Equiv.swap z x = Equiv.swap x y :=
    Equiv.swap_mul_swap_mul_swap hyz hxy.symm
  have h := norm_differenceVector_mul_mul_le ψ (Equiv.swap z x) (Equiv.swap y z)
  rw [hc, norm_differenceVector, norm_differenceVector, norm_differenceVector,
    swapEnergy_comm ψ z x] at h
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  nlinarith

theorem swapEnergy_le_of_triangle (ψ : (V → Fin p) → ℂ) {x y z : V} (hxy : x ≠ y) (hyz : y ≠ z) :
    swapEnergy p ψ x y ≤ 18 * swapEnergy p ψ x z +
      2 * (Real.sqrt (swapEnergy p ψ y z) - Real.sqrt (swapEnergy p ψ x z)) ^ 2 := by
  have h := sqrt_swapEnergy_le ψ hxy hyz
  have r0 := Real.sqrt_nonneg (swapEnergy p ψ x y)
  have e1 := Real.sq_sqrt (swapEnergy_nonneg ψ x y)
  have e2 := Real.sq_sqrt (swapEnergy_nonneg ψ x z)
  set r := Real.sqrt (swapEnergy p ψ x y)
  set a := Real.sqrt (swapEnergy p ψ x z)
  set b := Real.sqrt (swapEnergy p ψ y z)
  rw [← e1, ← e2]
  nlinarith [sq_nonneg (3 * a - (b - a)), mul_le_mul h h r0 (by linarith)]

end

end B0118

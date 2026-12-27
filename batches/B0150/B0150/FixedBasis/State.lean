module

public import B0150.Statements.Main
public import B0077.Choi.ProductApproximation

@[expose] public section

namespace B0150

open B0077 Finset Matrix

noncomputable def controlledHadamardFactor (n : ℕ) (k : Fin 2) (i : Fin (n + 1)) : Fin 2 → ℂ :=
  fun l => if k = 0 then
      (if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) * (if l = 0 then 1 else 0)
    else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if i = 0 then (if l = 1 then 1 else 0) else 1)

theorem star_inv_sqrt_two : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

theorem norm_inv_sqrt_two_sq : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 2⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem inv_sqrt_two_pow (n : ℕ) :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ n = ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ := by
  rw [inv_pow, ← Complex.ofReal_pow, sqrt_pow_eq 2 (by norm_num) n]

theorem prod_ite_eq_ite_eq {m : ℕ} (x y : Fin m → Fin 2) :
    ∏ i, (if x i = y i then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  rw [Finset.prod_boole]
  simp [funext_iff]

theorem controlledHadamardState_eq_sum (n : ℕ) :
    controlledHadamardState n =
      ∑ k, productVector (D := fun _ => 2) (controlledHadamardFactor n k) := by
  funext x
  have h0 : productVector (D := fun _ => 2) (controlledHadamardFactor n 0) x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if x = 0 then 1 else 0) := by
    have e : ∀ i, controlledHadamardFactor n 0 i (x i) =
        (if i = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 1) * (if x i = 0 then 1 else 0) :=
      fun i => by simp [controlledHadamardFactor]
    simp only [productVector]
    rw [Finset.prod_congr rfl fun i _ => e i, prod_mul_distrib, ← prod_ite_eq_ite_eq x 0]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply]
  have h1 : productVector (D := fun _ => 2) (controlledHadamardFactor n 1) x =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ (n + 1) * (if x 0 = 1 then 1 else 0) := by
    have e : ∀ i, controlledHadamardFactor n 1 i (x i) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (if i = 0 then (if x i = 1 then 1 else 0) else 1) :=
      fun i => by simp [controlledHadamardFactor]
    simp only [productVector]
    rw [Finset.prod_congr rfl fun i _ => e i, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_apply, Fin.sum_univ_two, h0, h1]
  simp only [controlledHadamardState]
  rw [← inv_sqrt_two_pow, div_eq_mul_inv, pow_succ]
  split_ifs <;> ring

theorem star_productVector_dotProduct_controlledHadamardState (n : ℕ)
    (v : Fin (n + 1) → Fin 2 → ℂ) :
    star (productVector (D := fun _ => 2) v) ⬝ᵥ controlledHadamardState n =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (star (v 0 0) * ∏ j : Fin n, star (v j.succ 0)) +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (star (v 0 1) * ∏ j : Fin n,
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (star (v j.succ 0) + star (v j.succ 1)))) := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
  have a0 : star (v 0) ⬝ᵥ controlledHadamardFactor n 0 0 = c * star (v 0 0) := by
    simp [controlledHadamardFactor, dotProduct, ← hc]
    ring
  have a1 : star (v 0) ⬝ᵥ controlledHadamardFactor n 1 0 = c * star (v 0 1) := by
    simp [controlledHadamardFactor, dotProduct, ← hc]
    ring
  have b0 : ∀ j : Fin n, star (v j.succ) ⬝ᵥ controlledHadamardFactor n 0 j.succ =
      star (v j.succ 0) := fun j => by
    simp [controlledHadamardFactor, dotProduct, Fin.succ_ne_zero]
  have b1 : ∀ j : Fin n, star (v j.succ) ⬝ᵥ controlledHadamardFactor n 1 j.succ =
      c * (star (v j.succ 0) + star (v j.succ 1)) := fun j => by
    simp [controlledHadamardFactor, dotProduct, Fin.succ_ne_zero, ← hc]
    ring
  rw [controlledHadamardState_eq_sum, Fin.sum_univ_two, dotProduct_add, dotProduct_productVector,
    dotProduct_productVector, Fin.prod_univ_succ, Fin.prod_univ_succ, a0, a1,
    Finset.prod_congr rfl fun j _ => b0 j, Finset.prod_congr rfl fun j _ => b1 j]
  ring

end B0150

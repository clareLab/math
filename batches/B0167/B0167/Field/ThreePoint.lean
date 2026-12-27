module

public import B0167.Exclusion.FieldLaw
public import B0167.Exclusion.Selection

@[expose] public section

namespace B0167

open Finset

noncomputable section

variable {n s : ℕ}

def fieldDefect (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ) (f : (Fin n → Fin s) → ℝ)
    (x y : Fin n) : ℝ :=
  (∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y))) / 2

theorem fieldDirichletForm_eq_fieldDefect (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ)
    (w : Matrix (Fin n) (Fin n) ℝ) (f : (Fin n → Fin s) → ℝ) :
    fieldDirichletForm k A w f =
      ∑ x, ∑ y, if x < y then w x y * fieldDefect k A f x y else 0 := rfl

theorem fieldDefect_nonneg {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (f : (Fin n → Fin s) → ℝ) (x y : Fin n) : 0 ≤ fieldDefect k A f x y := by
  unfold fieldDefect
  refine div_nonneg (Finset.sum_nonneg fun σ _ => div_nonneg ?_ ?_) zero_le_two
  · exact mul_nonneg (fieldLaw_nonneg hA σ) (sq_nonneg _)
  · exact (mul_pos (hA x (σ x)) (hA y (σ y))).le

theorem fieldDefect_symm (k : Fin s → ℕ) (A : Fin n → Fin s → ℝ) (f : (Fin n → Fin s) → ℝ)
    (x y : Fin n) : fieldDefect k A f x y = fieldDefect k A f y x := by
  unfold fieldDefect
  rw [Equiv.swap_comm]
  congr 1
  exact Finset.sum_congr rfl fun σ _ => by rw [mul_comm (A x (σ x))]

theorem sum_fieldLaw_mul_comp_swap_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (g : (Fin n → Fin s) → ℝ) (a b : Fin n) :
    ∑ σ, fieldLaw k A σ * g (σ ∘ Equiv.swap a b) ^ 2 ≤
      K ^ 2 * ∑ σ, fieldLaw k A σ * g σ ^ 2 := by
  have hA0 : ∀ x c, 0 < A x c := fun x c => lt_of_lt_of_le one_pos (hA x c).1
  have e : ∑ σ, fieldLaw k A σ * g (σ ∘ Equiv.swap a b) ^ 2 =
      ∑ σ, fieldLaw k A (σ ∘ Equiv.swap a b) * g σ ^ 2 := by
    rw [← sum_comp_swap_eq (fun σ => fieldLaw k A (σ ∘ Equiv.swap a b) * g σ ^ 2) a b]
    exact Finset.sum_congr rfl fun σ _ => by simp only [comp_swap_comp_swap]
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 := fieldLaw_comp_le (k := k) hA σ (Equiv.swap a b)
  have h2 : K ^ (Equiv.swap a b).support.card ≤ K ^ 2 :=
    pow_le_pow_right₀ hK (card_support_swap_le a b)
  have h3 : fieldLaw k A (σ ∘ Equiv.swap a b) ≤ K ^ 2 * fieldLaw k A σ :=
    h1.trans (mul_le_mul_of_nonneg_right h2 (fieldLaw_nonneg (k := k) hA0 σ))
  calc fieldLaw k A (σ ∘ Equiv.swap a b) * g σ ^ 2 ≤ K ^ 2 * fieldLaw k A σ * g σ ^ 2 :=
        mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    _ = K ^ 2 * (fieldLaw k A σ * g σ ^ 2) := by ring

theorem fieldDefect_le_half {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 1 ≤ A x a) (f : (Fin n → Fin s) → ℝ) (x y : Fin n) :
    fieldDefect k A f x y ≤
      (∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2) / 2 := by
  have hA0 : ∀ x c, 0 < A x c := fun x c => lt_of_lt_of_le one_pos (hA x c)
  unfold fieldDefect
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => ?_) zero_le_two
  refine div_le_self (mul_nonneg (fieldLaw_nonneg (k := k) hA0 σ) (sq_nonneg _)) ?_
  nlinarith [hA x (σ x), hA y (σ y)]

theorem le_fieldDefect {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (f : (Fin n → Fin s) → ℝ) (x y : Fin n) :
    ∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 ≤
      2 * K ^ 2 * fieldDefect k A f x y := by
  have hA0 : ∀ x c, 0 < A x c := fun x c => lt_of_lt_of_le one_pos (hA x c).1
  unfold fieldDefect
  rw [show 2 * K ^ 2 * ((∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 /
      (A x (σ x) * A y (σ y))) / 2) = K ^ 2 * ∑ σ, fieldLaw k A σ *
      (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 / (A x (σ x) * A y (σ y)) by ring, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hp : 0 < A x (σ x) * A y (σ y) := mul_pos (hA0 _ _) (hA0 _ _)
  have hK : 0 ≤ K := le_trans zero_le_one ((hA x (σ x)).1.trans (hA x (σ x)).2)
  have hle : A x (σ x) * A y (σ y) ≤ K ^ 2 := by
    rw [sq]
    exact mul_le_mul (hA _ _).2 (hA _ _).2 (hA0 _ _).le hK
  have hu := mul_nonneg (fieldLaw_nonneg (k := k) hA0 σ)
    (sq_nonneg (f σ - f (σ ∘ Equiv.swap x y)))
  rw [mul_div_assoc', le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left hle hu).trans (le_of_eq (mul_comm _ _))

theorem swap_swap_swap_apply {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (t : Fin n) :
    Equiv.swap x z (Equiv.swap z y (Equiv.swap x z t)) = Equiv.swap x y t := by
  by_cases htx : t = x
  · subst htx
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxy.symm
      hyz, Equiv.swap_apply_left]
  by_cases hty : t = y
  · subst hty
    rw [Equiv.swap_apply_of_ne_of_ne htx hyz, Equiv.swap_apply_right, Equiv.swap_apply_right,
      Equiv.swap_apply_right]
  by_cases htz : t = z
  · subst htz
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hxz hxy, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne htx hty]
  rw [Equiv.swap_apply_of_ne_of_ne htx htz, Equiv.swap_apply_of_ne_of_ne htz hty,
    Equiv.swap_apply_of_ne_of_ne htx htz, Equiv.swap_apply_of_ne_of_ne htx hty]

theorem fieldDefect_le_three_point {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (f : (Fin n → Fin s) → ℝ)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    fieldDefect k A f x y ≤ 6 * K ^ 6 * (fieldDefect k A f x z + fieldDefect k A f z y) := by
  have hA0 : ∀ x c, 0 < A x c := fun x c => lt_of_lt_of_le one_pos (hA x c).1
  set g : (Fin n → Fin s) → ℝ := fun σ => f σ - f (σ ∘ Equiv.swap x z) with hg
  set h : (Fin n → Fin s) → ℝ := fun σ => f σ - f (σ ∘ Equiv.swap z y) with hh
  have hcomp : ∀ σ : Fin n → Fin s,
      ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y) ∘ Equiv.swap x z = σ ∘ Equiv.swap x y :=
    fun σ => funext fun t => by
      simp only [Function.comp_apply]
      rw [swap_swap_swap_apply hxy hxz hyz]
  have hsplit : ∀ σ, f σ - f (σ ∘ Equiv.swap x y) =
      g σ + h (σ ∘ Equiv.swap x z) + g ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y) := fun σ => by
    simp only [hg, hh]
    rw [hcomp]
    ring
  have hμ0 : ∀ σ, 0 ≤ fieldLaw k A σ := fieldLaw_nonneg hA0
  have e1 : ∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x y)) ^ 2 ≤
      3 * (∑ σ, fieldLaw k A σ * g σ ^ 2 + ∑ σ, fieldLaw k A σ * h (σ ∘ Equiv.swap x z) ^ 2 +
        ∑ σ, fieldLaw k A σ * g ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [hsplit σ]
    have key : (g σ + h (σ ∘ Equiv.swap x z) + g ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y)) ^ 2 ≤
        3 * (g σ ^ 2 + h (σ ∘ Equiv.swap x z) ^ 2 +
          g ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y) ^ 2) := by
      nlinarith [sq_nonneg (g σ - h (σ ∘ Equiv.swap x z)),
        sq_nonneg (h (σ ∘ Equiv.swap x z) - g ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y)),
        sq_nonneg (g σ - g ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y))]
    have := mul_le_mul_of_nonneg_left key (hμ0 σ)
    linarith
  have e2 := sum_fieldLaw_mul_comp_swap_le (k := k) hK hA h x z
  have e3 := sum_fieldLaw_mul_comp_swap_le (k := k) hK hA (fun τ => g (τ ∘ Equiv.swap z y)) x z
  have e4 := sum_fieldLaw_mul_comp_swap_le (k := k) hK hA g z y
  have d1 := fieldDefect_le_half (k := k) (fun x a => (hA x a).1) f x y
  have d2 := le_fieldDefect (k := k) hA f x z
  have d3 := le_fieldDefect (k := k) hA f z y
  have hd2 := fieldDefect_nonneg (k := k) hA0 f x z
  have hd3 := fieldDefect_nonneg (k := k) hA0 f z y
  have hK2 : K ^ 2 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK4 : K ^ 4 ≤ K ^ 6 := pow_le_pow_right₀ hK (by norm_num)
  have hK2' : 1 ≤ K ^ 2 := one_le_pow₀ hK
  simp only [hg, hh] at e1 e2 e3 e4
  set Exz := ∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap x z)) ^ 2
  set Ezy := ∑ σ, fieldLaw k A σ * (f σ - f (σ ∘ Equiv.swap z y)) ^ 2
  have hE3 : ∑ σ, fieldLaw k A σ *
      (f ((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y) -
        f (((σ ∘ Equiv.swap x z) ∘ Equiv.swap z y) ∘ Equiv.swap x z)) ^ 2 ≤ K ^ 4 * Exz := by
    have h4 := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ K ^ 2)
    have h5 : K ^ 2 * (K ^ 2 * Exz) = K ^ 4 * Exz := by ring
    linarith
  have hExz0 : 0 ≤ Exz := Finset.sum_nonneg fun σ _ => mul_nonneg (hμ0 σ) (sq_nonneg _)
  have hEzy0 : 0 ≤ Ezy := Finset.sum_nonneg fun σ _ => mul_nonneg (hμ0 σ) (sq_nonneg _)
  have m1 := mul_le_mul_of_nonneg_right hK2 hd2
  have m2 := mul_le_mul_of_nonneg_right hK4 hd3
  have m3 := mul_le_mul_of_nonneg_left d2 (by positivity : (0 : ℝ) ≤ K ^ 4)
  have m4 := mul_le_mul_of_nonneg_left d3 (by positivity : (0 : ℝ) ≤ K ^ 2)
  have m5 := mul_le_mul_of_nonneg_right hK4 hd2
  have m6 := mul_nonneg (pow_nonneg (le_trans zero_le_one hK) 6) hd3
  nlinarith [m1, m2, m3, m4, m5, m6, e1, e2, e3, hE3, d1, d2, d3]

end

end B0167

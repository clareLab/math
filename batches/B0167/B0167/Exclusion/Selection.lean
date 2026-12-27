module

public import B0167.Exclusion.LinearTest

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

def colourWeight (a : Fin s) (v : Fin n → ℝ) (z : Fin n) (c : Fin s) : ℝ :=
  if c = a then v z else 1

def productTest (a : Fin s) (v : Fin n → ℝ) (σ : Fin n → Fin s) : ℝ :=
  ∏ z, colourWeight a v z (σ z)

theorem productTest_nonneg (a : Fin s) {v : Fin n → ℝ} (hv : ∀ z, 0 ≤ v z)
    (σ : Fin n → Fin s) : 0 ≤ productTest a v σ :=
  Finset.prod_nonneg fun z _ => by
    unfold colourWeight
    split_ifs
    · exact hv z
    · exact zero_le_one

theorem productTest_sq (a : Fin s) (v : Fin n → ℝ) (σ : Fin n → Fin s) :
    productTest a v σ ^ 2 = productTest a (fun z => v z ^ 2) σ := by
  unfold productTest
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun z _ => ?_
  unfold colourWeight
  split_ifs <;> simp

theorem productTest_comp_swap (a : Fin s) (v : Fin n → ℝ) (σ : Fin n → Fin s) {x y : Fin n}
    (hxy : x ≠ y) :
    productTest a v (σ ∘ Equiv.swap x y) *
        (colourWeight a v x (σ x) * colourWeight a v y (σ y)) =
      productTest a v σ * (colourWeight a v x (σ y) * colourWeight a v y (σ x)) :=
  prod_comp_swap_mul σ hxy

theorem colourWeight_of_eq {a c : Fin s} (v : Fin n → ℝ) (z : Fin n) (h : c = a) :
    colourWeight a v z c = v z :=
  ite_eq_left h

theorem colourWeight_of_ne {a c : Fin s} (v : Fin n → ℝ) (z : Fin n) (h : c ≠ a) :
    colourWeight a v z c = 1 :=
  ite_eq_right h

theorem productTest_comp_swap_of_mem (a : Fin s) (v : Fin n → ℝ) {σ : Fin n → Fin s}
    {x y : Fin n} (hxy : x ≠ y) (hx : σ x = a) (hy : σ y ≠ a) :
    productTest a v (σ ∘ Equiv.swap x y) * v x = productTest a v σ * v y := by
  have h := productTest_comp_swap a v σ hxy
  rw [colourWeight_of_eq v x hx, colourWeight_of_ne v y hy, colourWeight_of_ne v x hy,
    colourWeight_of_eq v y hx, mul_one, one_mul] at h
  exact h

theorem productTest_comp_swap_of_iff (a : Fin s) {v : Fin n → ℝ} (hv : ∀ z, 0 < v z)
    {σ : Fin n → Fin s} {x y : Fin n} (hxy : x ≠ y) (h : σ x = a ↔ σ y = a) :
    productTest a v (σ ∘ Equiv.swap x y) = productTest a v σ := by
  have e := productTest_comp_swap a v σ hxy
  by_cases hx : σ x = a
  · have hy := h.1 hx
    rw [colourWeight_of_eq v x hx, colourWeight_of_eq v y hy, colourWeight_of_eq v x hy,
      colourWeight_of_eq v y hx] at e
    have hp : v x * v y ≠ 0 := (mul_pos (hv x) (hv y)).ne'
    exact mul_right_cancel₀ hp e
  · have hy : σ y ≠ a := fun e' => hx (h.2 e')
    rw [colourWeight_of_ne v x hx, colourWeight_of_ne v y hy, colourWeight_of_ne v x hy,
      colourWeight_of_ne v y hx] at e
    simpa using e

theorem comp_swap_comp_swap (σ : Fin n → Fin s) (x y : Fin n) :
    (σ ∘ Equiv.swap x y) ∘ Equiv.swap x y = σ := by
  funext z
  simp

theorem fieldLaw_le_comp_swap {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (σ : Fin n → Fin s) (x y : Fin n) :
    fieldLaw k A σ ≤ K ^ 2 * fieldLaw k A (σ ∘ Equiv.swap x y) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have h := fieldLaw_comp_le (k := k) hA (σ ∘ Equiv.swap x y) (Equiv.swap x y)
  rw [comp_swap_comp_swap] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (card_support_swap_le x y))
    (fieldLaw_nonneg hA0 _))

theorem mul_sum_swap_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (a : Fin s) {u : Fin n → ℝ} (hu : ∀ z, 0 < u z)
    {x y : Fin n} (hxy : x ≠ y) :
    u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then fieldLaw k A σ * productTest a u σ else 0) ≤
      K ^ 2 * u x *
        ∑ σ, (if σ y = a ∧ σ x ≠ a then fieldLaw k A σ * productTest a u σ else 0) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hu0 : ∀ z, 0 ≤ u z := fun z => (hu z).le
  have hsw : ∀ σ : Fin n → Fin s, (σ ∘ Equiv.swap x y) y = σ x ∧
      (σ ∘ Equiv.swap x y) x = σ y := fun σ => by
    simp [Function.comp_apply]
  calc u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then fieldLaw k A σ * productTest a u σ else 0)
      = ∑ σ, (if σ x = a ∧ σ y ≠ a then u y * (fieldLaw k A σ * productTest a u σ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ σ, (if σ x = a ∧ σ y ≠ a then K ^ 2 * u x * (fieldLaw k A (σ ∘ Equiv.swap x y) *
          productTest a u (σ ∘ Equiv.swap x y)) else 0) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        split_ifs with h
        · have e := productTest_comp_swap_of_mem a u hxy h.1 h.2
          have hμ := fieldLaw_le_comp_swap (k := k) hK hA σ x y
          have hf := productTest_nonneg a hu0 σ
          have hf' := productTest_nonneg a hu0 (σ ∘ Equiv.swap x y)
          calc u y * (fieldLaw k A σ * productTest a u σ)
              = fieldLaw k A σ * (productTest a u (σ ∘ Equiv.swap x y) * u x) := by
                rw [e]
                ring
            _ ≤ K ^ 2 * fieldLaw k A (σ ∘ Equiv.swap x y) *
                (productTest a u (σ ∘ Equiv.swap x y) * u x) :=
                mul_le_mul_of_nonneg_right hμ (mul_nonneg hf' (hu0 x))
            _ = _ := by ring
        · exact le_rfl
    _ = ∑ σ, (if (σ ∘ Equiv.swap x y) y = a ∧ (σ ∘ Equiv.swap x y) x ≠ a then
          K ^ 2 * u x * (fieldLaw k A (σ ∘ Equiv.swap x y) *
            productTest a u (σ ∘ Equiv.swap x y)) else 0) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [(hsw σ).1, (hsw σ).2]
    _ = ∑ σ, (if σ y = a ∧ σ x ≠ a then
          K ^ 2 * u x * (fieldLaw k A σ * productTest a u σ) else 0) :=
        sum_comp_swap_eq (fun τ => if τ y = a ∧ τ x ≠ a then
          K ^ 2 * u x * (fieldLaw k A τ * productTest a u τ) else 0) x y
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring

theorem sum_indicator_eq_of_mem {k : Fin s → ℕ} {σ : Fin n → Fin s} (hσ : σ ∈ colourings k)
    (a : Fin s) : ∑ y, (if σ y = a then (1 : ℝ) else 0) = k a := by
  rw [Finset.sum_boole, card_filter_eq_of_mem_colourings hσ a]

theorem selection_upper {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (a : Fin s) {u : Fin n → ℝ} (hu : ∀ z, 1 ≤ u z)
    (x : Fin n) :
    ((n : ℝ) - k a) * ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0) ≤
      K ^ 2 * u x * k a * ∑ σ, fieldLaw k A σ * productTest a u σ := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hu0 : ∀ z, 0 < u z := fun z => lt_of_lt_of_le one_pos (hu z)
  have hW : ∀ σ, 0 ≤ fieldLaw k A σ * productTest a u σ := fun σ =>
    mul_nonneg (fieldLaw_nonneg hA0 σ) (productTest_nonneg a (fun z => (hu0 z).le) σ)
  set W : (Fin n → Fin s) → ℝ := fun σ => fieldLaw k A σ * productTest a u σ with hWdef
  have hstep : ∀ y, u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then W σ else 0) ≤
      K ^ 2 * u x * ∑ σ, (if σ y = a ∧ σ x ≠ a then W σ else 0) := by
    intro y
    by_cases hxy : x = y
    · subst hxy
      have h0 : ∀ σ : Fin n → Fin s, (if σ x = a ∧ σ x ≠ a then W σ else 0) = 0 :=
        fun σ => ite_eq_right fun h => h.2 h.1
      simp only [h0, Finset.sum_const_zero, mul_zero, le_refl]
    · exact mul_sum_swap_le hK hA a hu0 hxy
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ univ) => hstep y
  have hL : ∑ y, u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then W σ else 0) =
      ∑ σ, (if σ x = a then W σ * ∑ y, (if σ y = a then 0 else u y) else 0) := by
    have e1 : ∀ y, u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then W σ else 0) =
        ∑ σ, u y * (if σ x = a ∧ σ y ≠ a then W σ else 0) := fun y => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : σ y = a
      · rw [ite_eq_right fun h' => h'.2 hy, ite_eq_left hy]
        ring
      · rw [ite_eq_left ⟨h, hy⟩, ite_eq_right hy]
        ring
    · exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right fun h' => h h'.1, mul_zero]
  have hR : ∑ y, K ^ 2 * u x * ∑ σ, (if σ y = a ∧ σ x ≠ a then W σ else 0) =
      K ^ 2 * u x * ∑ σ, (if σ x = a then 0 else W σ * ∑ y, (if σ y = a then 1 else 0)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h' => h'.2 h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : σ y = a
      · rw [ite_eq_left ⟨hy, h⟩, ite_eq_left hy, mul_one]
      · rw [ite_eq_right fun h' => hy h'.1, ite_eq_right hy, mul_zero]
  rw [hL, hR] at hsum
  have hlow : ((n : ℝ) - k a) * ∑ σ, (if σ x = a then W σ else 0) ≤
      ∑ σ, (if σ x = a then W σ * ∑ y, (if σ y = a then 0 else u y) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs with h
    · by_cases hσ : σ ∈ colourings k
      · have e : ∑ y, (if σ y = a then (0 : ℝ) else 1) = n - k a := by
          have : ∀ y, (if σ y = a then (0 : ℝ) else 1) = 1 - (if σ y = a then 1 else 0) :=
            fun y => by split_ifs <;> ring
          rw [Finset.sum_congr rfl fun y _ => this y, Finset.sum_sub_distrib,
            sum_indicator_eq_of_mem hσ a, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
        have hle : ∑ y, (if σ y = a then (0 : ℝ) else 1) ≤
            ∑ y, (if σ y = a then 0 else u y) :=
          Finset.sum_le_sum fun y _ => by split_ifs <;> simp [hu y]
        rw [e] at hle
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hle (hW σ)
      · have h0 : W σ = 0 := by
          simp only [hWdef, fieldLaw_eq_zero hσ, zero_mul]
        rw [h0, mul_zero, zero_mul]
    · rw [mul_zero]
  have hup : ∑ σ, (if σ x = a then 0 else W σ * ∑ y, (if σ y = a then (1 : ℝ) else 0)) ≤
      k a * ∑ σ, W σ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hσ : σ ∈ colourings k
    · rw [sum_indicator_eq_of_mem hσ a]
      split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _) (hW σ)
      · rw [mul_comm]
    · have h0 : W σ = 0 := by
        simp only [hWdef, fieldLaw_eq_zero hσ, zero_mul]
      simp [h0]
  have hK0 : 0 ≤ K ^ 2 * u x := mul_nonneg (sq_nonneg K) (hu0 x).le
  calc ((n : ℝ) - k a) * ∑ σ, (if σ x = a then W σ else 0)
      ≤ K ^ 2 * u x * ∑ σ, (if σ x = a then 0 else W σ * ∑ y, (if σ y = a then 1 else 0)) :=
        hlow.trans hsum
    _ ≤ K ^ 2 * u x * (k a * ∑ σ, W σ) := mul_le_mul_of_nonneg_left hup hK0
    _ = K ^ 2 * u x * k a * ∑ σ, W σ := by ring

theorem selection_lower {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (a : Fin s) {u : Fin n → ℝ} (hu : ∀ z, 1 ≤ u z)
    (x : Fin n) :
    u x * k a * (∑ σ, fieldLaw k A σ * productTest a u σ -
        ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0)) ≤
      K ^ 2 * (∑ y, u y) *
        ∑ σ, (if σ x = a then fieldLaw k A σ * productTest a u σ else 0) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  have hu0 : ∀ z, 0 < u z := fun z => lt_of_lt_of_le one_pos (hu z)
  have hW : ∀ σ, 0 ≤ fieldLaw k A σ * productTest a u σ := fun σ =>
    mul_nonneg (fieldLaw_nonneg hA0 σ) (productTest_nonneg a (fun z => (hu0 z).le) σ)
  set W : (Fin n → Fin s) → ℝ := fun σ => fieldLaw k A σ * productTest a u σ with hWdef
  have hstep : ∀ y, u x * ∑ σ, (if σ y = a ∧ σ x ≠ a then W σ else 0) ≤
      K ^ 2 * u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then W σ else 0) := by
    intro y
    by_cases hxy : y = x
    · subst hxy
      have h0 : ∀ σ : Fin n → Fin s, (if σ y = a ∧ σ y ≠ a then W σ else 0) = 0 :=
        fun σ => ite_eq_right fun h => h.2 h.1
      simp only [h0, Finset.sum_const_zero, mul_zero, le_refl]
    · exact mul_sum_swap_le hK hA a hu0 hxy
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ univ) => hstep y
  have hL : ∑ y, u x * ∑ σ, (if σ y = a ∧ σ x ≠ a then W σ else 0) =
      u x * ∑ σ, (if σ x = a then 0 else W σ * ∑ y, (if σ y = a then 1 else 0)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · exact Finset.sum_eq_zero fun y _ => ite_eq_right fun h' => h'.2 h
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : σ y = a
      · rw [ite_eq_left ⟨hy, h⟩, ite_eq_left hy, mul_one]
      · rw [ite_eq_right fun h' => hy h'.1, ite_eq_right hy, mul_zero]
  have hR : ∑ y, K ^ 2 * u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then W σ else 0) =
      K ^ 2 * ∑ σ, (if σ x = a then W σ * ∑ y, (if σ y = a then 0 else u y) else 0) := by
    have e1 : ∀ y, K ^ 2 * u y * ∑ σ, (if σ x = a ∧ σ y ≠ a then W σ else 0) =
        ∑ σ, K ^ 2 * u y * (if σ x = a ∧ σ y ≠ a then W σ else 0) :=
      fun y => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with h
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : σ y = a
      · rw [ite_eq_right fun h' => h'.2 hy, ite_eq_left hy]
        ring
      · rw [ite_eq_left ⟨h, hy⟩, ite_eq_right hy]
        ring
    · rw [mul_zero]
      exact Finset.sum_eq_zero fun y _ => by rw [ite_eq_right fun h' => h h'.1, mul_zero]
  rw [hL, hR] at hsum
  have hlow : k a * (∑ σ, W σ - ∑ σ, (if σ x = a then W σ else 0)) =
      ∑ σ, (if σ x = a then 0 else W σ * ∑ y, (if σ y = a then (1 : ℝ) else 0)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : σ ∈ colourings k
    · rw [sum_indicator_eq_of_mem hσ a]
      split_ifs <;> ring
    · have h0 : W σ = 0 := by
        simp only [hWdef, fieldLaw_eq_zero hσ, zero_mul]
      simp [h0]
  have hup : ∑ σ, (if σ x = a then W σ * ∑ y, (if σ y = a then 0 else u y) else 0) ≤
      (∑ y, u y) * ∑ σ, (if σ x = a then W σ else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    split_ifs
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun y _ => ?_) (hW σ)
      split_ifs
      · exact (hu0 y).le
      · exact le_rfl
    · rw [mul_zero]
  calc u x * k a * (∑ σ, W σ - ∑ σ, (if σ x = a then W σ else 0))
      = u x * ∑ σ, (if σ x = a then 0 else W σ * ∑ y, (if σ y = a then 1 else 0)) := by
        rw [mul_assoc, hlow]
    _ ≤ K ^ 2 * ∑ σ, (if σ x = a then W σ * ∑ y, (if σ y = a then 0 else u y) else 0) := hsum
    _ ≤ K ^ 2 * ((∑ y, u y) * ∑ σ, (if σ x = a then W σ else 0)) :=
        mul_le_mul_of_nonneg_left hup (sq_nonneg K)
    _ = _ := by ring

theorem exp_mul_card_eq_prod (a : Fin s) (S : Finset (Fin n)) (σ : Fin n → Fin s) (θ : ℝ) :
    exp (θ * ((S.filter fun x => σ x = a).card : ℝ)) =
      ∏ x ∈ S, (1 + (if σ x = a then exp θ - 1 else 0)) := by
  rw [mul_comm, Real.exp_nat_mul, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem sum_fieldLaw_mul_exp_le {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ} (hK : 1 ≤ K)
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (a : Fin s) (S : Finset (Fin n))
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ σ, fieldLaw k A σ * exp (θ * ((S.filter fun x => σ x = a).card : ℝ)) ≤
      exp (S.card * (K ^ 2 * k a / n) * (exp θ - 1)) := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  set e := exp θ - 1 with he
  have he0 : 0 ≤ e := by
    have := Real.add_one_le_exp θ
    linarith
  set p := K ^ 2 * k a / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hexp : ∀ σ : Fin n → Fin s, exp (θ * ((S.filter fun x => σ x = a).card : ℝ)) =
      ∑ T ∈ S.powerset, (if ∀ x ∈ T, σ x = a then e ^ T.card else 0) := by
    intro σ
    rw [exp_mul_card_eq_prod, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_ite_zero, Finset.prod_const, he]
    by_cases h : ∀ x ∈ T, σ x = a
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
  calc ∑ σ, fieldLaw k A σ * exp (θ * ((S.filter fun x => σ x = a).card : ℝ))
      = ∑ T ∈ S.powerset, e ^ T.card *
          ∑ σ, (if ∀ x ∈ T, σ x = a then fieldLaw k A σ else 0) := by
        simp only [hexp, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ T ∈ S.powerset, e ^ T.card * p ^ T.card :=
        Finset.sum_le_sum fun T _ =>
          mul_le_mul_of_nonneg_left (prob_subset_le hK hA hk a T) (pow_nonneg he0 _)
    _ = ∏ x ∈ S, (1 + e * p) := by
        rw [Finset.prod_one_add]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.prod_const, mul_pow]
    _ ≤ ∏ x ∈ S, exp (e * p) :=
        Finset.prod_le_prod₀ (fun x _ => by positivity) fun x _ => by
          have := Real.add_one_le_exp (e * p)
          linarith
    _ = exp (S.card * p * e) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]
        congr 1
        ring

end

end B0167

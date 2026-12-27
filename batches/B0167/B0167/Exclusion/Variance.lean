module

public import B0167.Exclusion.Occupation

@[expose] public section

namespace B0167

open Finset Real

noncomputable section

variable {n s : ℕ}

def occupationSum (a : Fin s) (u : Fin n → ℝ) (σ : Fin n → Fin s) : ℝ :=
  ∑ x, if σ x = a then u x else 0

def swapProbability (A : Fin n → Fin s → ℝ) (σ : Fin n → Fin s) (x y : Fin n) : ℝ :=
  A x (σ y) * A y (σ x) / (A x (σ x) * A y (σ y) + A x (σ y) * A y (σ x))

def pairIncrement (a : Fin s) (u : Fin n → ℝ) (σ : Fin n → Fin s) (x y : Fin n) : ℝ :=
  (u x - u y) * ((if σ x = a then 1 else 0) - (if σ y = a then 1 else 0))

theorem prod_comp_swap_mul {A : Fin n → Fin s → ℝ} (σ : Fin n → Fin s) {x y : Fin n}
    (hxy : x ≠ y) :
    (∏ z, A z (σ (Equiv.swap x y z))) * (A x (σ x) * A y (σ y)) =
      (∏ z, A z (σ z)) * (A x (σ y) * A y (σ x)) := by
  have hy : y ∈ (univ : Finset (Fin n)).erase x := Finset.mem_erase.2 ⟨hxy.symm, mem_univ y⟩
  rw [← Finset.mul_prod_erase univ _ (mem_univ x), ← Finset.mul_prod_erase _ _ hy,
    ← Finset.mul_prod_erase univ (fun z => A z (σ z)) (mem_univ x),
    ← Finset.mul_prod_erase _ (fun z => A z (σ z)) hy, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  have hrest : ∏ z ∈ ((univ : Finset (Fin n)).erase x).erase y, A z (σ (Equiv.swap x y z)) =
      ∏ z ∈ ((univ : Finset (Fin n)).erase x).erase y, A z (σ z) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have h1 := Finset.ne_of_mem_erase hz
    have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  rw [hrest]
  ring

theorem fieldLaw_comp_swap_mul {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} (σ : Fin n → Fin s)
    {x y : Fin n} (hxy : x ≠ y) :
    fieldLaw k A (σ ∘ Equiv.swap x y) * (A x (σ x) * A y (σ y)) =
      fieldLaw k A σ * (A x (σ y) * A y (σ x)) := by
  by_cases hσ : σ ∈ colourings k
  · unfold fieldLaw
    rw [ite_eq_left (comp_mem_colourings hσ _), ite_eq_left hσ, div_mul_eq_mul_div,
      div_mul_eq_mul_div]
    congr 1
    exact prod_comp_swap_mul σ hxy
  · rw [fieldLaw_eq_zero ((comp_mem_colourings_iff _).not.2 hσ), fieldLaw_eq_zero hσ]
    ring

theorem swapProbability_comp_swap (A : Fin n → Fin s → ℝ) (σ : Fin n → Fin s) {x y : Fin n}
    (hA : ∀ x a, 0 < A x a) :
    swapProbability A (σ ∘ Equiv.swap x y) x y = 1 - swapProbability A σ x y := by
  unfold swapProbability
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have h1 := mul_pos (hA x (σ x)) (hA y (σ y))
  have h2 := mul_pos (hA x (σ y)) (hA y (σ x))
  field_simp
  ring

theorem swapProbability_nonneg {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (σ : Fin n → Fin s) (x y : Fin n) : 0 ≤ swapProbability A σ x y := by
  unfold swapProbability
  have h1 := mul_pos (hA x (σ x)) (hA y (σ y))
  have h2 := mul_pos (hA x (σ y)) (hA y (σ x))
  positivity

theorem swapProbability_le_one {A : Fin n → Fin s → ℝ} (hA : ∀ x a, 0 < A x a)
    (σ : Fin n → Fin s) (x y : Fin n) : swapProbability A σ x y ≤ 1 := by
  unfold swapProbability
  have h1 := mul_pos (hA x (σ x)) (hA y (σ y))
  have h2 := mul_pos (hA x (σ y)) (hA y (σ x))
  rw [div_le_one (by linarith)]
  linarith

theorem swapProbability_ge {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (σ : Fin n → Fin s) (x y : Fin n) :
    1 / (2 * K ^ 2) ≤ swapProbability A σ x y := by
  unfold swapProbability
  have hK : 1 ≤ K := (hA x (σ x)).1.trans (hA x (σ x)).2
  have hN : 1 ≤ A x (σ y) * A y (σ x) := one_le_mul_of_one_le_of_one_le (hA x _).1 (hA y _).1
  have hD : A x (σ x) * A y (σ y) ≤ K ^ 2 := by
    rw [sq]
    exact mul_le_mul (hA x _).2 (hA y _).2 (zero_le_one.trans (hA y _).1)
      (zero_le_one.trans hK)
  have hD0 : 0 < A x (σ x) * A y (σ y) :=
    mul_pos (lt_of_lt_of_le one_pos (hA x _).1) (lt_of_lt_of_le one_pos (hA y _).1)
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have e1 : K ^ 2 ≤ K ^ 2 * (A x (σ y) * A y (σ x)) :=
    le_mul_of_one_le_right (by linarith) hN
  have e2 : A x (σ y) * A y (σ x) ≤ K ^ 2 * (A x (σ y) * A y (σ x)) :=
    le_mul_of_one_le_left (by linarith) hK2
  linarith

theorem fieldLaw_mul_swapProbability {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ}
    (hA : ∀ x a, 0 < A x a) (σ : Fin n → Fin s) {x y : Fin n} (hxy : x ≠ y) :
    fieldLaw k A (σ ∘ Equiv.swap x y) * swapProbability A (σ ∘ Equiv.swap x y) x y =
      fieldLaw k A σ * swapProbability A σ x y := by
  rw [swapProbability_comp_swap A σ hA]
  have h := fieldLaw_comp_swap_mul (k := k) (A := A) σ hxy
  unfold swapProbability
  have h1 := mul_pos (hA x (σ x)) (hA y (σ y))
  have h2 := mul_pos (hA x (σ y)) (hA y (σ x))
  have hs : A x (σ x) * A y (σ y) + A x (σ y) * A y (σ x) ≠ 0 := by positivity
  rw [one_sub_div hs, add_sub_cancel_right]
  rw [mul_div_assoc', mul_div_assoc', h]

theorem pairIncrement_comp_swap (a : Fin s) (u : Fin n → ℝ) (σ : Fin n → Fin s) (x y : Fin n) :
    pairIncrement a u (σ ∘ Equiv.swap x y) x y = -pairIncrement a u σ x y := by
  unfold pairIncrement
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  ring

theorem occupationSum_sub_comp_swap (a : Fin s) (u : Fin n → ℝ) (σ : Fin n → Fin s)
    {x y : Fin n} (hxy : x ≠ y) :
    occupationSum a u σ - occupationSum a u (σ ∘ Equiv.swap x y) = pairIncrement a u σ x y := by
  unfold occupationSum pairIncrement
  rw [← Equiv.sum_comp (Equiv.swap x y) fun z => if (σ ∘ Equiv.swap x y) z = a then u z else 0,
    ← Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_add x y hxy fun z hz => by
    simp only [Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne hz.1 hz.2, sub_self]]
  simp only [Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  split_ifs <;> ring

theorem sum_comp_swap_eq (F : (Fin n → Fin s) → ℝ) (x y : Fin n) :
    ∑ σ, F (σ ∘ Equiv.swap x y) = ∑ σ, F σ :=
  Equiv.sum_comp (compEquiv (Equiv.swap x y)) F

theorem sum_mul_eq_zero_of_anti {F G : (Fin n → Fin s) → ℝ} (x y : Fin n)
    (hF : ∀ σ, F (σ ∘ Equiv.swap x y) = -F σ) (hG : ∀ σ, G (σ ∘ Equiv.swap x y) = G σ) :
    ∑ σ, F σ * G σ = 0 := by
  have h := sum_comp_swap_eq (fun σ => F σ * G σ) x y
  simp only [hF, hG, neg_mul, Finset.sum_neg_distrib] at h
  linarith

theorem sum_mul_eq_half_of_anti {F G : (Fin n → Fin s) → ℝ} (x y : Fin n)
    (hF : ∀ σ, F (σ ∘ Equiv.swap x y) = -F σ) :
    ∑ σ, F σ * G σ = (∑ σ, F σ * (G σ - G (σ ∘ Equiv.swap x y))) / 2 := by
  have h := sum_comp_swap_eq (fun σ => F σ * G σ) x y
  simp only [hF, neg_mul, Finset.sum_neg_distrib] at h
  rw [eq_div_iff two_ne_zero]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

theorem pairIncrement_comp_swap_of_ne (a : Fin s) (u : Fin n → ℝ) (σ : Fin n → Fin s)
    {x y x' y' : Fin n} (h1 : x' ≠ x) (h2 : x' ≠ y) (h3 : y' ≠ x) (h4 : y' ≠ y) :
    pairIncrement a u (σ ∘ Equiv.swap x y) x' y' = pairIncrement a u σ x' y' := by
  unfold pairIncrement
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h3 h4]

theorem swapProbability_comp_swap_of_ne (A : Fin n → Fin s → ℝ) (σ : Fin n → Fin s)
    {x y x' y' : Fin n} (h1 : x' ≠ x) (h2 : x' ≠ y) (h3 : y' ≠ x) (h4 : y' ≠ y) :
    swapProbability A (σ ∘ Equiv.swap x y) x' y' = swapProbability A σ x' y' := by
  unfold swapProbability
  simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne h3 h4]

theorem matching_variance_ge {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) {m : ℕ} (p q : Fin m → Fin n)
    (hpq : ∀ i, p i ≠ q i)
    (hdisj : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j)
    (a : Fin s) (u : Fin n → ℝ) (c : ℝ) :
    1 / (8 * K ^ 2) * ∑ i, ∑ σ, fieldLaw k A σ * pairIncrement a u σ (p i) (q i) ^ 2 ≤
      ∑ σ, fieldLaw k A σ * (occupationSum a u σ - c) ^ 2 := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  set μ := fieldLaw k A with hμ
  set v : (Fin n → Fin s) → ℝ := fun σ => occupationSum a u σ - c with hv
  set δ : Fin m → (Fin n → Fin s) → ℝ := fun i σ => pairIncrement a u σ (p i) (q i) with hδ
  set r : Fin m → (Fin n → Fin s) → ℝ := fun i σ => swapProbability A σ (p i) (q i) with hr
  set φ : Fin m → (Fin n → Fin s) → ℝ := fun i σ => r i σ * δ i σ with hφ
  set e : Fin m → ℝ := fun i => (∑ σ, μ σ * r i σ * δ i σ ^ 2) / 2 with he
  have hanti : ∀ i σ, μ (σ ∘ Equiv.swap (p i) (q i)) * φ i (σ ∘ Equiv.swap (p i) (q i)) =
      -(μ σ * φ i σ) := by
    intro i σ
    simp only [hφ, hr, hδ, hμ]
    rw [pairIncrement_comp_swap, ← mul_assoc, fieldLaw_mul_swapProbability hA0 σ (hpq i)]
    ring
  have hP1 : ∀ i, ∑ σ, μ σ * v σ * φ i σ = e i := by
    intro i
    have h := sum_mul_eq_half_of_anti (F := fun σ => μ σ * φ i σ) (G := v) (p i) (q i)
      (hanti i)
    have e1 : ∀ σ, v σ - v (σ ∘ Equiv.swap (p i) (q i)) = δ i σ := fun σ => by
      simp only [hv, hδ]
      rw [sub_sub_sub_cancel_right]
      exact occupationSum_sub_comp_swap a u σ (hpq i)
    simp only [e1] at h
    rw [show ∑ σ, μ σ * v σ * φ i σ = ∑ σ, μ σ * φ i σ * v σ from
      Finset.sum_congr rfl fun σ _ => by ring, h, he]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => by simp only [hφ]; ring
  have hP2 : ∀ i j, i ≠ j → ∑ σ, μ σ * φ i σ * φ j σ = 0 := by
    intro i j hij
    obtain ⟨h1, h2, h3, h4⟩ := hdisj i j hij
    refine sum_mul_eq_zero_of_anti (F := fun σ => μ σ * φ i σ) (G := φ j) (p i) (q i)
      (hanti i) fun σ => ?_
    simp only [hφ, hr, hδ]
    rw [pairIncrement_comp_swap_of_ne a u σ (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4),
      swapProbability_comp_swap_of_ne A σ (Ne.symm h1) (Ne.symm h3) (Ne.symm h2) (Ne.symm h4)]
  have hP3 : ∀ i, ∑ σ, μ σ * φ i σ * φ i σ ≤ 2 * e i := by
    intro i
    rw [he, mul_div_cancel₀ _ two_ne_zero]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hr0 := swapProbability_nonneg hA0 σ (p i) (q i)
    have hr1 := swapProbability_le_one hA0 σ (p i) (q i)
    have hμ0 : 0 ≤ μ σ := fieldLaw_nonneg hA0 σ
    simp only [hφ, hr]
    have : swapProbability A σ (p i) (q i) ^ 2 ≤ swapProbability A σ (p i) (q i) := by nlinarith
    have hd := sq_nonneg (δ i σ)
    calc μ σ * (swapProbability A σ (p i) (q i) * δ i σ) *
          (swapProbability A σ (p i) (q i) * δ i σ) =
          μ σ * δ i σ ^ 2 * swapProbability A σ (p i) (q i) ^ 2 := by ring
      _ ≤ μ σ * δ i σ ^ 2 * swapProbability A σ (p i) (q i) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hμ0 hd)
      _ = μ σ * swapProbability A σ (p i) (q i) * δ i σ ^ 2 := by ring
  have hQ : ∀ i, 1 / (4 * K ^ 2) * ∑ σ, μ σ * δ i σ ^ 2 ≤ e i := by
    intro i
    rw [he, Finset.mul_sum, le_div_iff₀ two_pos, Finset.sum_mul]
    refine Finset.sum_le_sum fun σ _ => ?_
    have hg := swapProbability_ge hA σ (p i) (q i)
    have hμ0 : 0 ≤ μ σ := fieldLaw_nonneg hA0 σ
    have hd := mul_nonneg hμ0 (sq_nonneg (δ i σ))
    calc 1 / (4 * K ^ 2) * (μ σ * δ i σ ^ 2) * 2 = 1 / (2 * K ^ 2) * (μ σ * δ i σ ^ 2) := by
          ring
      _ ≤ r i σ * (μ σ * δ i σ ^ 2) := mul_le_mul_of_nonneg_right hg hd
      _ = μ σ * r i σ * δ i σ ^ 2 := by ring
  set W : (Fin n → Fin s) → ℝ := fun σ => ∑ i, φ i σ with hW
  have hexp : 0 ≤ ∑ σ, μ σ * v σ ^ 2 - ∑ i, e i + (∑ i, ∑ σ, μ σ * φ i σ * φ i σ) / 4 := by
    have h0 : 0 ≤ ∑ σ, μ σ * (v σ - W σ / 2) ^ 2 :=
      Finset.sum_nonneg fun σ _ => mul_nonneg (fieldLaw_nonneg hA0 σ) (sq_nonneg _)
    have hcross : ∑ σ, μ σ * v σ * W σ = ∑ i, e i := by
      simp only [hW, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => hP1 i
    have hsq : ∑ σ, μ σ * W σ ^ 2 = ∑ i, ∑ σ, μ σ * φ i σ * φ i σ := by
      have e2 : ∀ σ, μ σ * W σ ^ 2 = ∑ i, ∑ j, μ σ * φ i σ * φ j σ := fun σ => by
        simp only [hW]
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun σ _ => e2 σ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single i (fun j _ hji => hP2 i j (Ne.symm hji))
        (fun h => absurd (mem_univ i) h)]
    have e1 : ∑ σ, μ σ * (v σ - W σ / 2) ^ 2 =
        ∑ σ, μ σ * v σ ^ 2 - ∑ σ, μ σ * v σ * W σ + (∑ σ, μ σ * W σ ^ 2) / 4 := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1, hcross, hsq] at h0
    exact h0
  have hsum3 : ∑ i, ∑ σ, μ σ * φ i σ * φ i σ ≤ 2 * ∑ i, e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hP3 i
  have hsumQ : 1 / (4 * K ^ 2) * ∑ i, ∑ σ, μ σ * δ i σ ^ 2 ≤ ∑ i, e i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hQ i
  have hfin : ∑ i, e i ≤ 2 * ∑ σ, μ σ * v σ ^ 2 := by linarith
  have h8 : 1 / (8 * K ^ 2) = 1 / (4 * K ^ 2) / 2 := by ring
  show 1 / (8 * K ^ 2) * ∑ i, ∑ σ, μ σ * δ i σ ^ 2 ≤ ∑ σ, μ σ * v σ ^ 2
  rw [h8, div_mul_eq_mul_div, div_le_iff₀ two_pos]
  linarith

theorem sum_perm_apply_pair_eq {G : Fin n → Fin n → ℝ} (hG : ∀ x, G x x = 0) {b₁ b₂ : Fin n}
    (hb : b₁ ≠ b₂) :
    (n : ℝ) * (n - 1) * ∑ p : Equiv.Perm (Fin n), G (p b₁) (p b₂) =
      (n.factorial : ℝ) * ∑ x, ∑ y, G x y := by
  set F : Fin n → Fin n → ℝ := fun c₁ c₂ => ∑ p : Equiv.Perm (Fin n), G (p c₁) (p c₂) with hF
  have hconst : ∀ c₁ c₂, c₁ ≠ c₂ → F c₁ c₂ = F b₁ b₂ := by
    intro c₁ c₂ hc
    obtain ⟨ρ, h1, h2, -⟩ := exists_perm_apply_pair hb hc
    simp only [hF]
    rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, h1, h2]
  have hdiag : ∀ c, F c c = 0 := fun c => Finset.sum_eq_zero fun p _ => hG _
  have h1 : ∑ c₁, ∑ c₂, F c₁ c₂ = (n : ℝ) * (n - 1) * F b₁ b₂ := by
    have : ∀ c₁, ∑ c₂, F c₁ c₂ = ((n : ℝ) - 1) * F b₁ b₂ := by
      intro c₁
      have hn1 : 1 ≤ n := c₁.pos
      rw [← Finset.add_sum_erase univ _ (mem_univ c₁), hdiag, zero_add,
        Finset.sum_congr rfl fun c₂ hc₂ => hconst c₁ c₂ (Ne.symm (Finset.ne_of_mem_erase hc₂)),
        Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn1, Nat.cast_one]
    rw [Finset.sum_congr rfl fun c₁ _ => this c₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 : ∑ c₁, ∑ c₂, F c₁ c₂ = (n.factorial : ℝ) * ∑ x, ∑ y, G x y := by
    simp only [hF]
    rw [Finset.sum_congr rfl fun c₁ _ => Finset.sum_comm, Finset.sum_comm]
    have : ∀ p : Equiv.Perm (Fin n), ∑ c₁, ∑ c₂, G (p c₁) (p c₂) = ∑ x, ∑ y, G x y :=
      fun p => by
        rw [← Equiv.sum_comp p (fun x => ∑ y, G x y)]
        exact Finset.sum_congr rfl fun c₁ _ => Equiv.sum_comp p (fun y => G (p c₁) y)
    rw [Finset.sum_congr rfl fun p _ => this p, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  calc (n : ℝ) * (n - 1) * ∑ p : Equiv.Perm (Fin n), G (p b₁) (p b₂) =
        ∑ c₁, ∑ c₂, F c₁ c₂ := h1.symm
    _ = _ := h2

theorem sq_sub_indicator (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then (1 : ℝ) else 0) - (if Q then 1 else 0)) ^ 2 =
      (if P ∧ ¬Q then 1 else 0) + (if Q ∧ ¬P then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

theorem sum_sum_sq_sub {u : Fin n → ℝ} (hu : ∑ x, u x = 0) :
    ∑ x, ∑ y, (u x - u y) ^ 2 = 2 * n * ∑ x, u x ^ 2 := by
  have e : ∀ x, ∑ y, (u x - u y) ^ 2 = n * u x ^ 2 - 2 * u x * ∑ y, u y + ∑ y, u y ^ 2 :=
    fun x => by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ => e x, hu]
  simp only [mul_zero, sub_zero, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

theorem variance_occupationSum_ge {k : Fin s → ℕ} {A : Fin n → Fin s → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hA : ∀ x a, 1 ≤ A x a ∧ A x a ≤ K) (hk : ∑ a, k a = n) (hn : 2 ≤ n)
    (a : Fin s) (hka : 2 * k a ≤ n) (u : Fin n → ℝ) (hu : ∑ x, u x = 0) (c : ℝ) :
    (k a : ℝ) / (8 * K ^ 6 * n) * ∑ x, u x ^ 2 ≤
      ∑ σ, fieldLaw k A σ * (occupationSum a u σ - c) ^ 2 := by
  have hA0 : ∀ x a, 0 < A x a := fun x a => lt_of_lt_of_le one_pos (hA x a).1
  set V := ∑ σ, fieldLaw k A σ * (occupationSum a u σ - c) ^ 2 with hV
  set G : Fin n → Fin n → ℝ := fun x y =>
    ∑ σ, fieldLaw k A σ * pairIncrement a u σ x y ^ 2 with hG
  have hG0 : ∀ x, G x x = 0 := fun x => Finset.sum_eq_zero fun σ _ => by
    simp [pairIncrement]
  let i₁ : Fin (n / 2) → Fin n := fun i => ⟨2 * i, by have := i.isLt; omega⟩
  let i₂ : Fin (n / 2) → Fin n := fun i => ⟨2 * i + 1, by have := i.isLt; omega⟩
  have hne : ∀ i, i₁ i ≠ i₂ i := fun i h => by
    have := congrArg Fin.val h
    simp only [i₁, i₂] at this
    omega
  have hmatch : ∀ p : Equiv.Perm (Fin n),
      1 / (8 * K ^ 2) * ∑ i : Fin (n / 2), G (p (i₁ i)) (p (i₂ i)) ≤ V := by
    intro p
    refine matching_variance_ge hA (fun i => p (i₁ i)) (fun i => p (i₂ i)) (fun i h =>
      hne i (p.injective h)) (fun i j hij => ?_) a u c
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      (have := congrArg Fin.val (p.injective h)
       simp only [i₁, i₂] at this
       omega)
  set S := ∑ x, ∑ y, G x y with hS
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hfact : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hkey : 1 / (8 * K ^ 2) * ((n / 2 : ℕ) : ℝ) * S ≤ (n : ℝ) * (n - 1) * V := by
    have hsum : ∑ p : Equiv.Perm (Fin n), 1 / (8 * K ^ 2) *
        ∑ i : Fin (n / 2), G (p (i₁ i)) (p (i₂ i)) ≤ (n.factorial : ℝ) * V := by
      calc _ ≤ ∑ p : Equiv.Perm (Fin n), V := Finset.sum_le_sum fun p _ => hmatch p
        _ = n.factorial * V := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
    have hpair : ∀ i : Fin (n / 2), (n : ℝ) * (n - 1) *
        ∑ p : Equiv.Perm (Fin n), G (p (i₁ i)) (p (i₂ i)) = n.factorial * S :=
      fun i => sum_perm_apply_pair_eq hG0 (hne i)
    have hpairs : (n : ℝ) * (n - 1) * ∑ i : Fin (n / 2),
        ∑ p : Equiv.Perm (Fin n), G (p (i₁ i)) (p (i₂ i)) =
        ∑ i : Fin (n / 2), (n.factorial : ℝ) * S := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hpair i
    have hleft : (n : ℝ) * (n - 1) * ∑ p : Equiv.Perm (Fin n), 1 / (8 * K ^ 2) *
        ∑ i : Fin (n / 2), G (p (i₁ i)) (p (i₂ i)) =
        n.factorial * (1 / (8 * K ^ 2) * ((n / 2 : ℕ) : ℝ) * S) := by
      calc (n : ℝ) * (n - 1) * ∑ p : Equiv.Perm (Fin n), 1 / (8 * K ^ 2) *
            ∑ i : Fin (n / 2), G (p (i₁ i)) (p (i₂ i)) =
            1 / (8 * K ^ 2) * ((n : ℝ) * (n - 1) * ∑ i : Fin (n / 2),
              ∑ p : Equiv.Perm (Fin n), G (p (i₁ i)) (p (i₂ i))) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            ring
        _ = 1 / (8 * K ^ 2) * ∑ i : Fin (n / 2), (n.factorial : ℝ) * S := by rw [hpairs]
        _ = n.factorial * (1 / (8 * K ^ 2) * ((n / 2 : ℕ) : ℝ) * S) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have := mul_le_mul_of_nonneg_left hsum (mul_pos hn0 hn1).le
    rw [hleft] at this
    have h2 : n.factorial * (1 / (8 * K ^ 2) * ((n / 2 : ℕ) : ℝ) * S) ≤
        n.factorial * ((n : ℝ) * (n - 1) * V) := by
      calc _ ≤ (n : ℝ) * (n - 1) * (n.factorial * V) := this
        _ = _ := by ring
    exact le_of_mul_le_mul_left h2 hfact
  have hK4 : (0 : ℝ) < K ^ 4 := pow_pos (lt_of_lt_of_le one_pos hK) 4
  have hlow : ∀ x y, (u x - u y) ^ 2 * (2 * (k a * (n - k a)) / (n ^ 2 * K ^ 4)) ≤ G x y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy, hG0, sub_self]
      simp
    have hp1 := prob_mem_not_mem_ge hK hA hk a hxy
    have hp2 := prob_mem_not_mem_ge hK hA hk a (Ne.symm hxy)
    have hE : G x y = (u x - u y) ^ 2 *
        (∑ σ, (if σ x = a ∧ σ y ≠ a then fieldLaw k A σ else 0) +
          ∑ σ, (if σ y = a ∧ σ x ≠ a then fieldLaw k A σ else 0)) := by
      simp only [hG, pairIncrement]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [mul_pow, sq_sub_indicator]
      by_cases h1 : σ x = a <;> by_cases h2 : σ y = a <;> simp [h1, h2] <;> ring
    rw [hE]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [div_le_iff₀ (mul_pos (pow_pos hn0 2) hK4)]
    nlinarith
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have hK0 : K ≠ 0 := (lt_of_lt_of_le one_pos hK).ne'
  have hSlow : 4 * (k a * (n - k a)) / (n * K ^ 4) * ∑ x, u x ^ 2 ≤ S := by
    calc 4 * (k a * (n - k a)) / (n * K ^ 4) * ∑ x, u x ^ 2 =
          ∑ x, ∑ y, (u x - u y) ^ 2 * (2 * (k a * (n - k a)) / (n ^ 2 * K ^ 4)) := by
          simp_rw [← Finset.sum_mul]
          rw [sum_sum_sq_sub hu]
          field_simp
          ring
      _ ≤ S := Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hlow x y
  have hm : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : n - 1 ≤ 2 * (n / 2) := by omega
    have h' : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
    linarith
  have hnk : (n : ℝ) / 2 ≤ n - k a := by
    have : (2 : ℝ) * k a ≤ n := by exact_mod_cast hka
    linarith
  have hchain : (n : ℝ) * (n - 1) * ((k a : ℝ) / (8 * K ^ 6 * n) * ∑ x, u x ^ 2) ≤
      (n : ℝ) * (n - 1) * V := by
    calc (n : ℝ) * (n - 1) * ((k a : ℝ) / (8 * K ^ 6 * n) * ∑ x, u x ^ 2) =
          1 / (8 * K ^ 2) * (((n : ℝ) - 1) / 2) *
            (4 * (k a * ((n : ℝ) / 2)) / (n * K ^ 4) * ∑ x, u x ^ 2) := by
          field_simp
          ring
      _ ≤ 1 / (8 * K ^ 2) * ((n / 2 : ℕ) : ℝ) *
            (4 * (k a * (n - k a)) / (n * K ^ 4) * ∑ x, u x ^ 2) := by
          have hX0 : 0 ≤ ∑ x, u x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
          have hka0 : (0 : ℝ) ≤ k a := Nat.cast_nonneg _
          have hc : (0 : ℝ) ≤ 1 / (8 * K ^ 2) := by positivity
          have h0 : 0 ≤ 4 * (k a * ((n : ℝ) / 2)) / (n * K ^ 4) * ∑ x, u x ^ 2 :=
            mul_nonneg (div_nonneg (by positivity) (by positivity)) hX0
          have h1 : 4 * (k a * ((n : ℝ) / 2)) / (n * K ^ 4) * ∑ x, u x ^ 2 ≤
              4 * (k a * (n - k a)) / (n * K ^ 4) * ∑ x, u x ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right ?_ (by positivity)) hX0
            nlinarith
          calc 1 / (8 * K ^ 2) * (((n : ℝ) - 1) / 2) *
                (4 * (k a * ((n : ℝ) / 2)) / (n * K ^ 4) * ∑ x, u x ^ 2)
              ≤ 1 / (8 * K ^ 2) * ((n / 2 : ℕ) : ℝ) *
                (4 * (k a * ((n : ℝ) / 2)) / (n * K ^ 4) * ∑ x, u x ^ 2) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hc) h0
            _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc (Nat.cast_nonneg _))
      _ ≤ 1 / (8 * K ^ 2) * ((n / 2 : ℕ) : ℝ) * S := by
          have hc : (0 : ℝ) ≤ 1 / (8 * K ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_left hSlow (mul_nonneg hc (Nat.cast_nonneg _))
      _ ≤ (n : ℝ) * (n - 1) * V := hkey
  exact le_of_mul_le_mul_left hchain (mul_pos hn0 hn1)

end

end B0167

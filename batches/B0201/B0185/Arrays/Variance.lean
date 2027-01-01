module

public import B0185.Arrays.Sampling

@[expose] public section

noncomputable section

namespace B0185

open B0184

open Finset Real Classical Filter Topology

variable {A B : Type} [Fintype A] [Fintype B] {k : ℕ}

theorem iid_indic_square {q : B → ℝ} (hq : IsLaw q) (y : B) (a : Fin k → ℝ)
    (ha : ∑ i, a i = 0) :
    ∑ v : Fin k → B, (∏ i, q (v i)) * (∑ i, a i * indic (v i = y)) ^ 2 ≤
      q y * ∑ i, a i ^ 2 := by
  let w := fun v : Fin k → B => ∏ i, q (v i)
  have he : ∀ i j : Fin k, ∑ v, w v * (indic (v i = y) * indic (v j = y)) =
      q y * q y + if i = j then q y - q y * q y else 0 := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [indic_and, and_self, ↓reduceIte]
      rw [show ∑ v, w v * indic (v i = y) = q y from
        (sum_prod_single hq i (fun b => indic (b = y))).trans (sum_mul_indic_eq q y)]
      ring
    simp only [h, ↓reduceIte, add_zero]
    simpa only [sum_mul_indic_eq] using
      sum_prod_pair hq h (fun b => indic (b = y)) (fun b => indic (b = y))
  have hs : ∀ i j : Fin k, ∑ v, w v * (a i * indic (v i = y) * (a j * indic (v j = y))) =
      a i * a j * (q y * q y + if i = j then q y - q y * q y else 0) := by
    intro i j
    rw [← he, mul_sum]
    exact sum_congr rfl fun v _ => by ring
  simp only [sq, sum_mul_sum]
  rw [swap_three w (fun v i j => a i * indic (v i = y) * (a j * indic (v j = y)))]
  have diag : ∀ j, (∑ i, a i * a j * (if i = j then q y - q y * q y else 0)) =
      a j * a j * (q y - q y * q y) := by
    intro j
    rw [Fintype.sum_eq_single j fun i hi => by simp [hi]]
    simp
  simp only [hs, mul_add, sum_add_distrib, diag, ← sum_mul, ha, zero_mul, zero_add]
  have hn : 0 ≤ ∑ i, a i * a i := sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith [mul_nonneg hn (mul_self_nonneg (q y))]

def centeredIndicator (u : Fin k → A) (x : A) (i : Fin k) :=
  indic (u i = x) - (∑ j, indic (u j = x)) / k

omit [Fintype A] in
theorem centered_sum (hk : 0 < k) (u : Fin k → A) (x : A) :
    ∑ i, centeredIndicator u x i = 0 := by
  simp only [centeredIndicator, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp
  ring

theorem centered_squares (hk : 0 < k) (u : Fin k → A) :
    ∑ x, ∑ i, centeredIndicator u x i ^ 2 ≤ (k : ℝ) := by
  have he : ∀ x, ∑ i, centeredIndicator u x i ^ 2 ≤ ∑ i, indic (u i = x) := by
    intro x
    have e : ∀ i, indic (u i = x) ^ 2 = indic (u i = x) := by
      intro i
      unfold indic
      split <;> norm_num
    simp only [centeredIndicator, sub_sq, e, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := sq_nonneg (∑ i, indic (u i = x))
    field_simp
    nlinarith
  refine (sum_le_sum fun x _ => he x).trans ?_
  rw [sum_comm]
  simp [sum_indic_eq]

theorem empirical_covariance (u : Fin k → A) (v : Fin k → B) (x : A) (y : B) :
    let Q := empirical (fun i => (u i, v i))
    Q (x, y) - law Q Prod.fst x * law Q Prod.snd y =
      (∑ i, centeredIndicator u x i * indic (v i = y)) / k := by
  dsimp only
  rw [law_fst_prod, law_snd_prod]
  simp only [empirical_eq_sum, Fintype.card_fin, ← sum_div]
  rw [sum_comm (s := (univ : Finset B)), sum_comm (s := (univ : Finset A))]
  simp only [sum_pair_indic, sum_pair_indic']
  simp only [centeredIndicator, sub_mul, sum_sub_distrib, ← mul_sum, Prod.mk.injEq,
    ← indic_and]
  ring

theorem conditional_defect (hk : 0 < k) {q : B → ℝ} (hq : IsLaw q) (u : Fin k → A) :
    ∑ v : Fin k → B, (∏ i, q (v i)) * productDefect (empirical fun i => (u i, v i)) ≤
      1 / (k : ℝ) := by
  have hk' : (0 : ℝ) < k := by positivity
  simp only [productDefect, Fintype.sum_prod_type, empirical_covariance, div_pow,
    ← sum_div, mul_div_assoc']
  rw [div_le_div_iff₀ (by positivity) hk', swap_three]
  have hs := sum_le_sum fun y (_ : y ∈ univ) => sum_le_sum fun x (_ : x ∈ univ) =>
    iid_indic_square hq y _ (centered_sum hk u x)
  simp only [← mul_sum, ← sum_mul, hq.2, one_mul] at hs
  nlinarith [mul_le_mul_of_nonneg_right (hs.trans (centered_squares hk u)) hk'.le]

theorem sampleMean_defect (hk : 0 < k) (Q : Table A B) (hQ : IsProductTable Q) :
    sampleMean (fun u : Fin k → A × B => productDefect (empirical u)) Q ≤ 1 / k := by
  let p := law Q Prod.fst
  let q := law Q Prod.snd
  have hp := isLaw_law hQ.1 Prod.fst
  have hq := isLaw_law hQ.1 Prod.snd
  let e : (Fin k → A × B) ≃ (Fin k → A) × (Fin k → B) :=
    ⟨fun u => (fun i => (u i).1, fun i => (u i).2), fun z i => (z.1 i, z.2 i),
      fun _ => rfl, fun _ => rfl⟩
  unfold sampleMean
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  change ∑ u : Fin k → A, ∑ v : Fin k → B, (∏ i, Q (u i, v i)) *
    productDefect (empirical fun i => (u i, v i)) ≤ _
  simp only [hQ.2, prod_mul_distrib, mul_assoc, ← mul_sum]
  have hs : ∑ u : Fin k → A, ∏ i, p (u i) = 1 := by
    rw [← Fintype.prod_sum (fun _ : Fin k => p)]
    simp [p, hp.2]
  refine (sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (conditional_defect hk hq u)
    (prod_nonneg fun i _ => hp.1 (u i))).trans ?_
  rw [← sum_mul, show ∑ u : Fin k → A, ∏ i, law Q Prod.fst (u i) = 1 from hs, one_mul]

end B0185

module

public import B0172.Gaussian.ConeIntegral
public import B0172.Gaussian.Partition
public import B0172.Propeller.GramInequality
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Real Set
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem gram_det_three_nonneg (u v w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖w‖ ^ 2 + 2 * ⟪u, v⟫ * ⟪u, w⟫ * ⟪v, w⟫ - ‖u‖ ^ 2 * ⟪v, w⟫ ^ 2 -
      ‖v‖ ^ 2 * ⟪u, w⟫ ^ 2 - ‖w‖ ^ 2 * ⟪u, v⟫ ^ 2 := by
  have h := (Matrix.posSemidef_gram ℝ ![u, v, w]).det_nonneg
  rw [Matrix.det_fin_three] at h
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h
  rw [real_inner_comm u v, real_inner_comm u w, real_inner_comm v w] at h
  simp only [real_inner_self_eq_norm_sq] at h
  linarith

theorem inner_sq_le_norm_sq_mul (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := real_inner_mul_inner_self_le u v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  nlinarith

theorem gram_le_of_cone {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A)
    (hz : moment A ≠ 0) {u v : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ⟪u, moment A⟫ = 0) (hv : ⟪v, moment A⟫ = 0)
    (hAx : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A →
      0 ≤ ⟪moment A, x⟫ ∧ ⟪u, x⟫ ≤ (1 + a) * ⟪moment A, x⟫ ∧
        ⟪v, x⟫ ≤ (1 + b) * ⟪moment A, x⟫) :
    ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 ≤
      (9 * (1 + a) * (1 + b) * ‖moment A‖ / (√(2 * π)) ^ 3) ^ 2 := by
  set z := moment A with hzdef
  rcases le_or_gt (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) 0 with hD0 | hD0
  · exact hD0.trans (sq_nonneg _)
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hD0
  have hN : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hU : 0 < ‖u‖ := norm_pos_iff.2 hu0
  set e := ‖z‖⁻¹ • z with he
  set f := ‖u‖⁻¹ • u with hf
  set r := v - ⟪f, v⟫ • f with hr
  have hff : ⟪f, f⟫ = 1 := by
    rw [hf, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hfv : ⟪f, v⟫ = ⟪u, v⟫ / ‖u‖ := by
    rw [hf, real_inner_smul_left, div_eq_inv_mul]
  have hrr : ⟪r, r⟫ = ‖v‖ ^ 2 - ⟪f, v⟫ ^ 2 := by
    rw [hr]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hff]
    rw [real_inner_comm f v, real_inner_self_eq_norm_sq]
    ring
  have hr2 : ‖u‖ ^ 2 * ‖r‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq r, hrr, hfv]
    field_simp
  have hR : 0 < ‖r‖ := by
    rcases (norm_nonneg r).eq_or_lt with h0 | h0
    · rw [← h0] at hr2
      linarith
    · exact h0
  set g := ‖r‖⁻¹ • r with hg
  have hzu : ⟪z, u⟫ = 0 := by rw [real_inner_comm]; exact hu
  have hzv : ⟪z, v⟫ = 0 := by rw [real_inner_comm]; exact hv
  have hzf : ⟪z, f⟫ = 0 := by rw [hf, real_inner_smul_right, hzu, mul_zero]
  have hzr : ⟪z, r⟫ = 0 := by
    rw [hr, inner_sub_right, real_inner_smul_right, hzv, hzf]
    ring
  have hfr : ⟪f, r⟫ = 0 := by
    rw [hr, inner_sub_right, real_inner_smul_right, hff]
    ring
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']
  have hf1 : ‖f‖ = 1 := by
    rw [hf, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hU.ne']
  have hg1 : ‖g‖ = 1 := by
    rw [hg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hR.ne']
  have hef : ⟪e, f⟫ = 0 := by rw [he, real_inner_smul_left, hzf, mul_zero]
  have heg : ⟪e, g⟫ = 0 := by
    rw [he, hg, real_inner_smul_left, real_inner_smul_right, hzr, mul_zero, mul_zero]
  have hfg : ⟪f, g⟫ = 0 := by rw [hg, real_inner_smul_right, hfr, mul_zero]
  have hκa : 0 < (1 + a) * ‖z‖ := by positivity
  have hκb : 0 < (1 + b) * ‖z‖ := by positivity
  set β₁ := ‖u‖ / ((1 + a) * ‖z‖) with hβ₁
  set c := ⟪f, v⟫ / ((1 + b) * ‖z‖) with hc
  set β₂ := ‖r‖ / ((1 + b) * ‖z‖) with hβ₂
  have hβ₁0 : 0 < β₁ := by positivity
  have hβ₂0 : 0 < β₂ := by positivity
  have i1 : ∀ x, ⟪e, x⟫ = ⟪z, x⟫ / ‖z‖ := fun x ↦ by
    rw [he, real_inner_smul_left, div_eq_inv_mul]
  have i2 : ∀ x, β₁ * ⟪f, x⟫ = ⟪u, x⟫ / ((1 + a) * ‖z‖) := fun x ↦ by
    rw [hβ₁, hf, real_inner_smul_left]
    field_simp
  have i3 : ∀ x, c * ⟪f, x⟫ + β₂ * ⟪g, x⟫ = ⟪v, x⟫ / ((1 + b) * ‖z‖) := fun x ↦ by
    have hrx : ⟪r, x⟫ = ⟪v, x⟫ - ⟪f, v⟫ * ⟪f, x⟫ := by
      rw [hr, inner_sub_left, real_inner_smul_left]
    rw [hc, hβ₂, hg, real_inner_smul_left r x ‖r‖⁻¹, hrx]
    field_simp
    ring
  have hAx' : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A →
      0 ≤ ⟪e, x⟫ ∧ β₁ * ⟪f, x⟫ ≤ ⟪e, x⟫ ∧ c * ⟪f, x⟫ + β₂ * ⟪g, x⟫ ≤ ⟪e, x⟫ := by
    filter_upwards [hAx] with x hx hxA
    obtain ⟨h0, h1, h2⟩ := hx hxA
    rw [i1, i2, i3]
    refine ⟨div_nonneg h0 hN.le, ?_, ?_⟩
    · rw [div_le_div_iff₀ hκa hN]
      nlinarith [mul_le_mul_of_nonneg_right h1 hN.le]
    · rw [div_le_div_iff₀ hκb hN]
      nlinarith [mul_le_mul_of_nonneg_right h2 hN.le]
  have hcone := integral_cone_le he1 hf1 hg1 hef heg hfg hβ₁0 hβ₂0 c hA hAx'
  have hint : ∫ x in A, (⟪e, x⟫ + β₁ * ⟪f, x⟫ + (c * ⟪f, x⟫ + β₂ * ⟪g, x⟫))
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) = ‖z‖ := by
    have hfun : (fun x ↦ ⟪e, x⟫ + β₁ * ⟪f, x⟫ + (c * ⟪f, x⟫ + β₂ * ⟪g, x⟫)) =
        fun x ↦ ⟪‖z‖⁻¹ • z + ((1 + a) * ‖z‖)⁻¹ • u + ((1 + b) * ‖z‖)⁻¹ • v, x⟫ := by
      funext x
      rw [i1, i2, i3, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left]
      ring
    rw [hfun, ← inner_moment, ← hzdef, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, hu, hv, real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [hint, le_div_iff₀ (by positivity)] at hcone
  have hP : 0 < (√(2 * π)) ^ 3 := by positivity
  have hprod : (√(2 * π)) ^ 3 * (‖u‖ * ‖r‖) ≤ 9 * (1 + a) * (1 + b) * ‖z‖ := by
    have e1 : ‖z‖ * ((√(2 * π)) ^ 3 * (β₁ * β₂)) =
        (√(2 * π)) ^ 3 * (‖u‖ * ‖r‖) / ((1 + a) * (1 + b) * ‖z‖) := by
      rw [hβ₁, hβ₂]
      field_simp
    rw [e1, div_le_iff₀ (by positivity)] at hcone
    have hN2 : 0 < ‖z‖ := hN
    linarith
  have hle : ‖u‖ * ‖r‖ ≤ 9 * (1 + a) * (1 + b) * ‖z‖ / (√(2 * π)) ^ 3 := by
    rw [le_div_iff₀ hP]
    linarith
  rw [← hr2, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hle 2

theorem sub_mul_sub_le_of_score_cell {A : Fin k → Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsPartition A) (hneg : ∀ i j, i ≠ j → ⟪moment (A i), moment (A j)⟫ < 0)
    {a b c m : Fin k} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ham : a ≠ m) (hbm : b ≠ m)
    (hcm : c ≠ m) (hm0 : moment (A m) ≠ 0)
    (hle : ∀ j, ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A m →
      ⟪moment (A j), x⟫ ≤ ⟪moment (A m), x⟫)
    (hca : ‖moment (A c)‖ ≤ ‖moment (A a)‖) (hcb : ‖moment (A c)‖ ≤ ‖moment (A b)‖)
    (hmc : ‖moment (A m)‖ ≤ ‖moment (A c)‖) :
    (‖moment (A c)‖ ^ 2 - ‖moment (A m)‖ ^ 2) *
        (‖moment (A a)‖ ^ 2 + ‖moment (A b)‖ ^ 2 - 2 * ‖moment (A m)‖ ^ 2) ≤
      99 / π ^ 3 * ‖moment (A m)‖ ^ 2 := by
  have hN : 0 < ‖moment (A m)‖ := norm_pos_iff.2 hm0
  have hN2 : 0 < ‖moment (A m)‖ ^ 2 := by positivity
  set α : Fin k → ℝ := fun j ↦ -⟪moment (A j), moment (A m)⟫ / ‖moment (A m)‖ ^ 2 with hα
  have hαpos : ∀ j, j ≠ m → 0 < α j := fun j hj ↦
    div_pos (neg_pos.2 (hneg j m hj)) hN2
  have hinner : ∀ j, ⟪moment (A j), moment (A m)⟫ = -(α j * ‖moment (A m)‖ ^ 2) := fun j ↦ by
    simp only [hα]
    field_simp
  have hsum0 : ∑ j, ⟪moment (A j), moment (A m)⟫ = 0 := by
    rw [← sum_inner, sum_moment hA, inner_zero_left]
  have hg : ∑ j ∈ ({a, b, c} : Finset (Fin k)), -⟪moment (A j), moment (A m)⟫ ≤
      ‖moment (A m)‖ ^ 2 := by
    have hsub : ({a, b, c} : Finset (Fin k)) ⊆ Finset.univ.erase m := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [ham, hbm, hcm]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦ ?_).trans (le_of_eq ?_)
    · exact (neg_pos.2 (hneg j m (Finset.ne_of_mem_erase hj))).le
    · rw [Finset.sum_erase_eq_sub (Finset.mem_univ m), Finset.sum_neg_distrib, hsum0,
        real_inner_self_eq_norm_sq]
      ring
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hg
  have hαsum : α a + α b + α c ≤ 1 := by
    simp only [hα]
    rw [← add_div, ← add_div, div_le_one hN2]
    linarith
  have hαa := hαpos a ham
  have hαb := hαpos b hbm
  have hαc := hαpos c hcm
  have hall := ae_all_iff.2 hle
  have hAm : ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin n)), x ∈ A m →
      0 ≤ ⟪moment (A m), x⟫ := by
    filter_upwards [hall] with x hx hxA
    have h1 : ∑ j, ⟪moment (A j), x⟫ = 0 := by
      rw [← sum_inner, sum_moment hA, inner_zero_left]
    have h2 : ∑ j, ⟪moment (A j), x⟫ ≤ ∑ _j : Fin k, ⟪moment (A m), x⟫ :=
      Finset.sum_le_sum fun j _ ↦ hx j hxA
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Fin.pos m)
    nlinarith
  set u : Fin k → EuclideanSpace ℝ (Fin n) := fun j ↦ moment (A j) + α j • moment (A m)
    with hu
  have hu_orth : ∀ j, ⟪u j, moment (A m)⟫ = 0 := fun j ↦ by
    simp only [hu, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hinner j]
    ring
  have hpair : ∀ j l, j ≠ m → l ≠ m → ‖u j‖ ^ 2 * ‖u l‖ ^ 2 - ⟪u j, u l⟫ ^ 2 ≤
      (9 * (1 + α j) * (1 + α l) * ‖moment (A m)‖ / (√(2 * π)) ^ 3) ^ 2 := by
    intro j l hj hl
    refine gram_le_of_cone (hA.1 m) hm0 (hαpos j hj).le (hαpos l hl).le (hu_orth j)
      (hu_orth l) ?_
    filter_upwards [hall, hAm] with x hx h0 hxA
    refine ⟨h0 hxA, ?_, ?_⟩
    · simp only [hu, inner_add_left, real_inner_smul_left]
      nlinarith [hx j hxA]
    · simp only [hu, inner_add_left, real_inner_smul_left]
      nlinarith [hx l hxA]
  have hnorm : ∀ j, ‖u j‖ ^ 2 = ‖moment (A j)‖ ^ 2 - α j ^ 2 * ‖moment (A m)‖ ^ 2 :=
    fun j ↦ by
      rw [← real_inner_self_eq_norm_sq (u j)]
      simp only [hu, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      rw [real_inner_comm (moment (A j)) (moment (A m)), hinner j]
      ring
  have hinn : ∀ j l, ⟪u j, u l⟫ =
      ⟪moment (A j), moment (A l)⟫ - α j * α l * ‖moment (A m)‖ ^ 2 := fun j l ↦ by
    simp only [hu, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (moment (A l)) (moment (A m)), hinner j, hinner l]
    ring
  have hneg' : ∀ j l, j ≠ l → j ≠ m → l ≠ m → ⟪u j, u l⟫ < 0 := fun j l hjl hj hl ↦ by
    rw [hinn]
    have := mul_pos (mul_pos (hαpos j hj) (hαpos l hl)) hN2
    linarith [hneg j l hjl]
  have h12 := hneg' a b hab ham hbm
  have h13 := hneg' a c hac ham hcm
  have h23 := hneg' b c hbc hbm hcm
  have hp : ⟪u a, u b⟫ * ⟪u a, u c⟫ * ⟪u b, u c⟫ ≤ 0 :=
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg h12 h13) h23).le
  have hxle : ∀ j, j ≠ m → α j ≤ 1 → ‖moment (A j)‖ ^ 2 - ‖moment (A m)‖ ^ 2 ≤ ‖u j‖ ^ 2 := by
    intro j hj h1
    rw [hnorm]
    have h0 := (hαpos j hj).le
    have : α j ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hsq : ∀ {p q : ℝ}, 0 ≤ p → p ≤ q → p ^ 2 ≤ q ^ 2 := fun hp hpq ↦
    pow_le_pow_left₀ hp hpq 2
  have key := mul_add_le_of_det_nonneg (sq_nonneg ‖u a‖) (sq_nonneg ‖u b‖) (sq_nonneg ‖u c‖) hp
    (inner_sq_le_norm_sq_mul _ _) (inner_sq_le_norm_sq_mul _ _) (inner_sq_le_norm_sq_mul _ _)
    (gram_det_three_nonneg (u a) (u b) (u c))
    (sub_nonneg.2 (hsq (norm_nonneg _) hmc))
    (sub_le_sub_right (hsq (norm_nonneg _) hca) _) (sub_le_sub_right (hsq (norm_nonneg _) hcb) _)
    (hxle a ham (by linarith)) (hxle b hbm (by linarith)) (hxle c hcm (by linarith))
  have hP2 : ((√(2 * π)) ^ 3) ^ 2 = 8 * π ^ 3 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
    ring
  have hR : ∀ j l, (9 * (1 + α j) * (1 + α l) * ‖moment (A m)‖ / (√(2 * π)) ^ 3) ^ 2 =
      81 / (8 * π ^ 3) * ((1 + α j) ^ 2 * (1 + α l) ^ 2) * ‖moment (A m)‖ ^ 2 := fun j l ↦ by
    rw [div_pow, hP2]
    ring
  have hab' := hpair a b ham hbm
  have hac' := hpair a c ham hcm
  have hbc' := hpair b c hbm hcm
  rw [hR] at hab' hac' hbc'
  have hS := sum_sq_one_add_mul_le hαa.le hαb.le hαc.le hαsum
  have hpos : 0 ≤ 81 / (8 * π ^ 3) * ‖moment (A m)‖ ^ 2 := by positivity
  have hS' := mul_le_mul_of_nonneg_left hS hpos
  have e99 : 81 / (8 * π ^ 3) * ‖moment (A m)‖ ^ 2 * (88 / 9) =
      99 / π ^ 3 * ‖moment (A m)‖ ^ 2 := by
    field_simp
    ring
  nlinarith

end B0172

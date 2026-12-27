module

public import B0156.Graph.KronReduction

@[expose] public section

namespace B0156

open Finset

variable {n : ℕ}

noncomputable def edgeFactor (L : Finset (Fin n)) (x y : Fin n) : ℝ :=
  1 + (if x ∈ L then 1 / 2 else 0) + (if y ∈ L then 1 / 2 else 0)

lemma one_le_edgeFactor (L : Finset (Fin n)) (x y : Fin n) : 1 ≤ edgeFactor L x y := by
  unfold edgeFactor
  split_ifs <;> norm_num

lemma edgeFactor_le_two (L : Finset (Fin n)) (x y : Fin n) : edgeFactor L x y ≤ 2 := by
  unfold edgeFactor
  split_ifs <;> norm_num

lemma edgeFactor_le_insert (L : Finset (Fin n)) (k x y : Fin n) :
    edgeFactor L x y ≤ edgeFactor (insert k L) x y := by
  unfold edgeFactor
  have h1 : (if x ∈ L then (1 : ℝ) / 2 else 0) ≤ if x ∈ insert k L then 1 / 2 else 0 := by
    by_cases hx : x ∈ L
    · rw [ite_eq_left hx, ite_eq_left (mem_insert_of_mem hx)]
    · rw [ite_eq_right hx]
      split_ifs <;> norm_num
  have h2 : (if y ∈ L then (1 : ℝ) / 2 else 0) ≤ if y ∈ insert k L then 1 / 2 else 0 := by
    by_cases hy : y ∈ L
    · rw [ite_eq_left hy, ite_eq_left (mem_insert_of_mem hy)]
    · rw [ite_eq_right hy]
      split_ifs <;> norm_num
  linarith

lemma edgeFactor_insert {L : Finset (Fin n)} {k : Fin n} (hk : k ∉ L) (x y : Fin n) :
    edgeFactor (insert k L) x y =
      edgeFactor L x y + (if x = k then 1 / 2 else 0) + (if y = k then 1 / 2 else 0) := by
  unfold edgeFactor
  have hx : (if x ∈ insert k L then (1 : ℝ) / 2 else 0) =
      (if x ∈ L then 1 / 2 else 0) + if x = k then 1 / 2 else 0 := by
    by_cases h : x = k
    · rw [h, ite_eq_left (mem_insert_self k L), ite_eq_right hk, ite_eq_left rfl, zero_add]
    · rw [ite_eq_right h, add_zero]
      simp only [mem_insert, h, false_or]
  have hy : (if y ∈ insert k L then (1 : ℝ) / 2 else 0) =
      (if y ∈ L then 1 / 2 else 0) + if y = k then 1 / 2 else 0 := by
    by_cases h : y = k
    · rw [h, ite_eq_left (mem_insert_self k L), ite_eq_right hk, ite_eq_left rfl, zero_add]
    · rw [ite_eq_right h, add_zero]
      simp only [mem_insert, h, false_or]
  rw [hx, hy]
  ring

section OneStep

variable {u a b : Fin n → Fin n → ℝ}

lemma sum_mul_edgeFactor_insert (hu : IsWeight u) (has : ∀ x y, a x y = a y x)
    {L : Finset (Fin n)} {k : Fin n} (hk : k ∉ L) :
    ∑ x, ∑ y, u x y * a x y * edgeFactor (insert k L) x y =
      ∑ x, ∑ y, u x y * a x y * edgeFactor L x y + ∑ y, u k y * a k y := by
  simp only [edgeFactor_insert hk, mul_add, sum_add_distrib]
  have h1 : ∑ x, ∑ y, u x y * a x y * (if x = k then (1 : ℝ) / 2 else 0) =
      (1 / 2) * ∑ y, u k y * a k y := by
    rw [Fintype.sum_eq_single k fun x hx => by simp [hx], mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [ite_eq_left rfl]
    ring
  have h2 : ∑ x, ∑ y, u x y * a x y * (if y = k then (1 : ℝ) / 2 else 0) =
      (1 / 2) * ∑ y, u k y * a k y := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single k fun y hy => by simp [hy], ite_eq_left rfl, hu.1 x k, has x k]
    ring
  rw [h1, h2]
  ring

lemma kronStep_mul_edgeFactor_le (hu : IsWeight u) (ha : ∀ x y, 0 ≤ a x y) {k : Fin n}
    (hpath : ∀ x y, x ≠ k → y ≠ k → x ≠ y → a x y ≤ 2 * (a x k + a k y))
    (L : Finset (Fin n)) (x y : Fin n) :
    kronStep u k x y * a x y * edgeFactor L x y ≤
      u x y * a x y * edgeFactor L x y - (if x = k then u x y * a x y else 0) -
        (if y = k then u x y * a x y else 0) +
        4 * (u x k * u k y / degree u k * (a x k + a k y)) := by
  have hq : 0 ≤ u x k * u k y / degree u k :=
    div_nonneg (mul_nonneg (hu.2.1 x k) (hu.2.1 k y)) (degree_nonneg hu k)
  have hq' : 0 ≤ u x k * u k y / degree u k * (a x k + a k y) :=
    mul_nonneg hq (add_nonneg (ha x k) (ha k y))
  have hc1 := one_le_edgeFactor L x y
  have hc2 := edgeFactor_le_two L x y
  have huxy := hu.2.1 x y
  have haxy := ha x y
  have hc : 0 ≤ u x y * a x y * (edgeFactor L x y - 1) :=
    mul_nonneg (mul_nonneg huxy haxy) (by linarith)
  unfold kronStep
  by_cases hxk : x = k
  · by_cases hyk : y = k
    · have h0 : u x y = 0 := by
        rw [hxk, hyk]
        exact hu.2.2 k
      rw [ite_eq_left (Or.inl hxk), ite_eq_left hxk, ite_eq_left hyk, h0]
      linarith
    · rw [ite_eq_left (Or.inl hxk), ite_eq_left hxk, ite_eq_right hyk]
      linarith
  by_cases hyk : y = k
  · rw [ite_eq_left (Or.inr (Or.inl hyk)), ite_eq_right hxk, ite_eq_left hyk]
    linarith
  by_cases hxy : x = y
  · have h0 : u x y = 0 := by
      rw [hxy]
      exact hu.2.2 y
    rw [ite_eq_left (Or.inr (Or.inr hxy)), ite_eq_right hxk, ite_eq_right hyk, h0]
    linarith
  rw [ite_eq_right (show ¬ (x = k ∨ y = k ∨ x = y) by tauto), ite_eq_right hxk,
    ite_eq_right hyk]
  have h3 : u x k * u k y / degree u k * a x y * edgeFactor L x y ≤
      u x k * u k y / degree u k * (2 * (a x k + a k y)) * 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (hpath x y hxk hyk hxy) hq) hc2 (by linarith)
      (mul_nonneg hq (by linarith [ha x k, ha k y]))
  nlinarith

lemma sum_kronStep_mul_edgeFactor_le (hu : IsWeight u) (ha : ∀ x y, 0 ≤ a x y)
    (has : ∀ x y, a x y = a y x) {k : Fin n}
    (hpath : ∀ x y, x ≠ k → y ≠ k → x ≠ y → a x y ≤ 2 * (a x k + a k y))
    (L : Finset (Fin n)) :
    ∑ x, ∑ y, kronStep u k x y * a x y * edgeFactor L x y ≤
      ∑ x, ∑ y, u x y * a x y * edgeFactor L x y + 6 * ∑ y, u k y * a k y := by
  have hA0 : 0 ≤ ∑ y, u k y * a k y := sum_nonneg fun y _ => mul_nonneg (hu.2.1 k y) (ha k y)
  have hsum := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) =>
    kronStep_mul_edgeFactor_le hu ha hpath L x y
  have e1 : ∑ x, ∑ y, (if x = k then u x y * a x y else 0) = ∑ y, u k y * a k y := by
    rw [Fintype.sum_eq_single k fun x hx => by simp [hx]]
    simp only [↓reduceIte]
  have e2 : ∑ x, ∑ y, (if y = k then u x y * a x y else 0) = ∑ y, u k y * a k y := by
    refine sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_eq_single k fun y hy => by simp [hy], ite_eq_left rfl, hu.1 x k, has x k]
  have hcol : ∑ x, u x k = degree u k := by
    unfold degree
    exact sum_congr rfl fun x _ => hu.1 x k
  have hAx : ∑ x, u x k * a x k = ∑ y, u k y * a k y :=
    sum_congr rfl fun x _ => by rw [hu.1 x k, has x k]
  have e3 : ∑ x, ∑ y, 4 * (u x k * u k y / degree u k * (a x k + a k y)) ≤
      8 * ∑ y, u k y * a k y := by
    have hDD : degree u k / degree u k ≤ 1 := div_self_le_one _
    have e4 : ∀ x y, 4 * (u x k * u k y / degree u k * (a x k + a k y)) =
        4 * (u x k * a x k) * (u k y / degree u k) +
          4 * (u k y * a k y) * (u x k / degree u k) := fun x y => by ring
    have e5 : ∑ x, ∑ y, 4 * (u x k * u k y / degree u k * (a x k + a k y)) =
        4 * (∑ x, u x k * a x k) * (degree u k / degree u k) +
          4 * (∑ y, u k y * a k y) * (degree u k / degree u k) := by
      simp only [e4, sum_add_distrib]
      rw [sum_comm (f := fun x y => 4 * (u k y * a k y) * (u x k / degree u k))]
      simp only [← mul_sum, ← sum_mul, ← sum_div]
      rw [hcol]
      unfold degree
      ring
    rw [e5, hAx]
    nlinarith
  simp only [sum_add_distrib, sum_sub_distrib] at hsum
  rw [e1, e2] at hsum
  linarith

theorem kronStep_potential_le (hu : IsWeight u) (ha : ∀ x y, 0 ≤ a x y)
    (has : ∀ x y, a x y = a y x) (hb : ∀ x y, 0 ≤ b x y) {k : Fin n}
    (hpath : ∀ x y, x ≠ k → y ≠ k → x ≠ y → a x y ≤ 2 * (a x k + a k y))
    {L : Finset (Fin n)} (hk : k ∉ L) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : 1 - p ≤ 1 / 6) :
    p * ∑ x, ∑ y, u x y * (a x y + b x y) * edgeFactor L x y +
        (1 - p) * ∑ x, ∑ y, kronStep u k x y * a x y * edgeFactor L x y ≤
      ∑ x, ∑ y, u x y * (a x y + p * b x y) * edgeFactor (insert k L) x y := by
  have hA0 : 0 ≤ ∑ y, u k y * a k y := sum_nonneg fun y _ => mul_nonneg (hu.2.1 k y) (ha k y)
  have hbig : ∑ x, ∑ y, u x y * (a x y + p * b x y) * edgeFactor (insert k L) x y =
      ∑ x, ∑ y, u x y * a x y * edgeFactor L x y + ∑ y, u k y * a k y +
        p * ∑ x, ∑ y, u x y * b x y * edgeFactor (insert k L) x y := by
    have e : ∀ x y, u x y * (a x y + p * b x y) * edgeFactor (insert k L) x y =
        u x y * a x y * edgeFactor (insert k L) x y +
          p * (u x y * b x y * edgeFactor (insert k L) x y) := fun x y => by ring
    simp only [e, sum_add_distrib, ← mul_sum]
    rw [sum_mul_edgeFactor_insert hu has hk]
  have hkeep : ∑ x, ∑ y, u x y * (a x y + b x y) * edgeFactor L x y =
      ∑ x, ∑ y, u x y * a x y * edgeFactor L x y +
        ∑ x, ∑ y, u x y * b x y * edgeFactor L x y := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    ring
  have hbmono : ∑ x, ∑ y, u x y * b x y * edgeFactor L x y ≤
      ∑ x, ∑ y, u x y * b x y * edgeFactor (insert k L) x y :=
    sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (edgeFactor_le_insert L k x y) (mul_nonneg (hu.2.1 x y) (hb x y))
  have hdel := sum_kronStep_mul_edgeFactor_le hu ha has hpath L
  rw [hbig, hkeep]
  have h1 := mul_le_mul_of_nonneg_left hdel (show (0 : ℝ) ≤ 1 - p by linarith)
  have h2 := mul_le_mul_of_nonneg_left hbmono hp0
  nlinarith

end OneStep

end B0156

module

public import B0088.Entropy.Basic

@[expose] public section

namespace B0088

open Matrix Finset Real

noncomputable def bregman (x y : ℝ) : ℝ :=
  x * Real.log x - x * Real.log y - x + y

theorem sq_sub_sqrt_le_bregman {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (√x - √y) ^ 2 ≤ bregman x y := by
  rcases hx.eq_or_lt with rfl | hx'
  · simp [bregman, Real.sq_sqrt hy.le]
  · obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ x = a ^ 2 :=
      ⟨√x, Real.sqrt_pos.mpr hx', (Real.sq_sqrt hx).symm⟩
    obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ y = b ^ 2 :=
      ⟨√y, Real.sqrt_pos.mpr hy, (Real.sq_sqrt hy.le).symm⟩
    rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le]
    have hl := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at hl
    have h1 : a * (b / a - 1) = b - a := by
      field_simp
    have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hl ha.le
    have h3 : a * (a * (Real.log b - Real.log a)) ≤ a * (b - a) :=
      mul_le_mul_of_nonneg_left h2 ha.le
    unfold bregman
    rw [Real.log_pow, Real.log_pow]
    push_cast
    nlinarith [h3, h1]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem quadratic_eq_sum_sq {P U : Matrix ι ι ℝ} {p : ι → ℝ}
    (hP : ∀ a b, P a b = ∑ j, p j * (U a j * U b j)) (w : ι → ℝ) :
    ∑ a, ∑ b, w a * P a b * w b = ∑ j, p j * (∑ a, U a j * w a) ^ 2 := by
  calc ∑ a, ∑ b, w a * P a b * w b = ∑ a, ∑ b, ∑ j, p j * (U a j * w a) * (U b j * w b) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [hP, mul_sum, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ a, ∑ b, p j * (U a j * w a) * (U b j * w b) := sum_comm_cycle
    _ = ∑ j, p j * (∑ a, U a j * w a) ^ 2 := by
        refine sum_congr rfl fun j _ => ?_
        rw [sq, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun a _ => by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring

theorem expand_right {W : Matrix ι ι ℝ} (hW : W ∈ Matrix.unitaryGroup ι ℝ) (x y : ι → ℝ)
    (O : Matrix ι ι ℝ) : ∑ a, ∑ b, x a * O a b * y b =
      ∑ k, (∑ c, y c * W c k) * ∑ a, ∑ b, x a * O a b * W b k := by
  calc ∑ a, ∑ b, x a * O a b * y b
      = ∑ a, ∑ b, ∑ k, (∑ c, y c * W c k) * (x a * O a b * W b k) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        have hy := sum_mul_sum_mul_of_mem_unitaryGroup hW y b
        rw [← hy, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        have : ∑ c, W c k * y c = ∑ c, y c * W c k := sum_congr rfl fun c _ => mul_comm _ _
        rw [this]
        ring
    _ = ∑ k, ∑ a, ∑ b, (∑ c, y c * W c k) * (x a * O a b * W b k) := sum_comm_cycle
    _ = _ := by simp only [mul_sum]

theorem expand_left {W : Matrix ι ι ℝ} (hW : W ∈ Matrix.unitaryGroup ι ℝ) (x y : ι → ℝ)
    (O : Matrix ι ι ℝ) : ∑ a, ∑ b, x a * O a b * y b =
      ∑ j, (∑ c, W c j * x c) * ∑ a, ∑ b, W a j * O a b * y b := by
  calc ∑ a, ∑ b, x a * O a b * y b
      = ∑ a, ∑ b, ∑ j, (∑ c, W c j * x c) * (W a j * O a b * y b) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        have hx := sum_mul_sum_mul_of_mem_unitaryGroup hW x a
        rw [← hx, sum_mul, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ a, ∑ b, (∑ c, W c j * x c) * (W a j * O a b * y b) := sum_comm_cycle
    _ = _ := by simp only [mul_sum]

theorem sum_overlap_sq_left {U V : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ)
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) (k : ι) : ∑ j, (∑ a, U a j * V a k) ^ 2 = 1 := by
  rw [sum_sq_sum_mul_of_mem_unitaryGroup hU (fun a => V a k)]
  have := sum_mul_col_of_mem_unitaryGroup hV k k
  simpa [sq] using this

theorem sum_overlap_sq_right {U V : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ)
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) (j : ι) : ∑ k, (∑ a, U a j * V a k) ^ 2 = 1 := by
  have e : ∀ k, (∑ a, U a j * V a k) ^ 2 = (∑ a, V a k * U a j) ^ 2 := fun k => by
    rw [sum_congr rfl fun a (_ : a ∈ univ) => mul_comm (U a j) (V a k)]
  simp only [e]
  rw [sum_sq_sum_mul_of_mem_unitaryGroup hV (fun a => U a j)]
  have := sum_mul_col_of_mem_unitaryGroup hU j j
  simpa [sq] using this

theorem sum_overlap_bregman {U V : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ)
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) {p m : ι → ℝ} (hp1 : ∑ j, p j = 1)
    (hm1 : ∑ k, m k = 1) :
    ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * bregman (p j) (m k) =
      ∑ j, p j * Real.log (p j) -
        ∑ k, (∑ j, (∑ a, U a j * V a k) ^ 2 * p j) * Real.log (m k) := by
  have e : ∀ j k, (∑ a, U a j * V a k) ^ 2 * bregman (p j) (m k) =
      (∑ a, U a j * V a k) ^ 2 * (p j * Real.log (p j)) -
        (∑ a, U a j * V a k) ^ 2 * p j * Real.log (m k) -
        (∑ a, U a j * V a k) ^ 2 * p j + (∑ a, U a j * V a k) ^ 2 * m k := by
    intro j k
    unfold bregman
    ring
  simp only [e, sum_add_distrib, sum_sub_distrib]
  have t1 : ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * (p j * Real.log (p j)) =
      ∑ j, p j * Real.log (p j) := by
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, sum_overlap_sq_right hU hV j, one_mul]
  have t2 : ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * p j * Real.log (m k) =
      ∑ k, (∑ j, (∑ a, U a j * V a k) ^ 2 * p j) * Real.log (m k) := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [sum_mul]
  have t3 : ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * p j = 1 := by
    rw [← hp1]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, sum_overlap_sq_right hU hV j, one_mul]
  have t4 : ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * m k = 1 := by
    rw [← hm1, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, sum_overlap_sq_left hU hV k, one_mul]
  rw [t1, t2, t3, t4]
  ring

omit [DecidableEq ι] in
theorem sum_overlap_sqrt_le_bregman {U V : Matrix ι ι ℝ} {p m : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hm : ∀ k, 0 ≤ m k) (hsupp : ∀ j k, m k = 0 → (∑ a, U a j * V a k) ^ 2 * p j = 0) :
    ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * (√(p j) - √(m k)) ^ 2 ≤
      ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * bregman (p j) (m k) := by
  refine sum_le_sum fun j _ => sum_le_sum fun k _ => ?_
  rcases (hm k).eq_or_lt with h0 | h0
  · rcases mul_eq_zero.mp (hsupp j k h0.symm) with hc | hc
    · simp [hc]
    · simp [hc, ← h0, bregman]
  · exact mul_le_mul_of_nonneg_left (sq_sub_sqrt_le_bregman (hp j) h0) (sq_nonneg _)

theorem trace_mul_sub_eq {U V P M O : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ)
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) {p m : ι → ℝ}
    (hP : ∀ a b, P a b = ∑ j, p j * (U a j * U b j))
    (hM : ∀ a b, M a b = ∑ k, m k * (V a k * V b k)) :
    trace (O * (P - M)) = ∑ j, ∑ k, (p j - m k) * (∑ a, U a j * V a k) *
      ∑ a, ∑ b, U a j * O a b * V b k := by
  have h1 : trace (O * P) = ∑ j, p j * ∑ a, ∑ b, U a j * O a b * U b j := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, hP]
    calc ∑ a, ∑ b, O a b * ∑ j, p j * (U b j * U a j)
        = ∑ a, ∑ b, ∑ j, p j * (U a j * O a b * U b j) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∑ a, ∑ b, p j * (U a j * O a b * U b j) := sum_comm_cycle
      _ = _ := by simp only [mul_sum]
  have h2 : trace (O * M) = ∑ k, m k * ∑ a, ∑ b, V a k * O a b * V b k := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, hM]
    calc ∑ a, ∑ b, O a b * ∑ k, m k * (V b k * V a k)
        = ∑ a, ∑ b, ∑ k, m k * (V a k * O a b * V b k) := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ k, ∑ a, ∑ b, m k * (V a k * O a b * V b k) := sum_comm_cycle
      _ = _ := by simp only [mul_sum]
  have h3 : ∀ j, ∑ a, ∑ b, U a j * O a b * U b j =
      ∑ k, (∑ a, U a j * V a k) * ∑ a, ∑ b, U a j * O a b * V b k := fun j =>
    expand_right hV (fun a => U a j) (fun a => U a j) O
  have h4 : ∀ k, ∑ a, ∑ b, V a k * O a b * V b k =
      ∑ j, (∑ a, U a j * V a k) * ∑ a, ∑ b, U a j * O a b * V b k := fun k =>
    expand_left hU (fun a => V a k) (fun a => V a k) O
  have hA : ∑ j, p j * ∑ a, ∑ b, U a j * O a b * U b j =
      ∑ j, ∑ k, p j * (∑ a, U a j * V a k) * ∑ a, ∑ b, U a j * O a b * V b k :=
    sum_congr rfl fun j _ => by rw [h3 j, mul_sum]; exact sum_congr rfl fun k _ => by ring
  have hB : ∑ k, m k * ∑ a, ∑ b, V a k * O a b * V b k =
      ∑ j, ∑ k, m k * (∑ a, U a j * V a k) * ∑ a, ∑ b, U a j * O a b * V b k := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => by rw [h4 k, mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [Matrix.mul_sub, trace_sub, h1, h2, hA, hB, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

omit [DecidableEq ι] in
theorem sq_sum_le_of_rows_cols {p m : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hm : ∀ k, 0 ≤ m k)
    (hp1 : ∑ j, p j = 1) (hm1 : ∑ k, m k = 1) (e o : ι → ι → ℝ)
    (hrow : ∀ j, ∑ k, o j k ^ 2 ≤ 1) (hcol : ∀ k, ∑ j, o j k ^ 2 ≤ 1) :
    (∑ j, ∑ k, (p j - m k) * e j k * o j k) ^ 2 ≤
      4 * ∑ j, ∑ k, e j k ^ 2 * (√(p j) - √(m k)) ^ 2 := by
  have hsplit : ∀ j k, (p j - m k) * e j k * o j k =
      e j k * (√(p j) - √(m k)) * (o j k * (√(p j) + √(m k))) := by
    intro j k
    have h1 := Real.sq_sqrt (hp j)
    have h2 := Real.sq_sqrt (hm k)
    linear_combination (e j k * o j k) * (h2 - h1)
  have hCS := sum_mul_sq_le_sq_mul_sq (univ : Finset (ι × ι))
    (fun x => e x.1 x.2 * (√(p x.1) - √(m x.2))) (fun x => o x.1 x.2 * (√(p x.1) + √(m x.2)))
  have hL : ∑ j, ∑ k, (p j - m k) * e j k * o j k = ∑ x : ι × ι,
      e x.1 x.2 * (√(p x.1) - √(m x.2)) * (o x.1 x.2 * (√(p x.1) + √(m x.2))) :=
    (Fintype.sum_prod_type' fun j k => (p j - m k) * e j k * o j k).symm.trans
      (sum_congr rfl fun x _ => hsplit x.1 x.2)
  have hF : ∑ x : ι × ι, (e x.1 x.2 * (√(p x.1) - √(m x.2))) ^ 2 =
      ∑ j, ∑ k, e j k ^ 2 * (√(p j) - √(m k)) ^ 2 :=
    (sum_congr rfl fun x _ => by ring).trans
      (Fintype.sum_prod_type' fun j k => e j k ^ 2 * (√(p j) - √(m k)) ^ 2)
  have hS' : ∑ j, ∑ k, (o j k * (√(p j) + √(m k))) ^ 2 ≤ 4 := by
    have hpt : ∀ j k, (o j k * (√(p j) + √(m k))) ^ 2 ≤
        2 * p j * o j k ^ 2 + 2 * m k * o j k ^ 2 := by
      intro j k
      have h1 := Real.sq_sqrt (hp j)
      have h2 := Real.sq_sqrt (hm k)
      have hab : (√(p j) + √(m k)) ^ 2 ≤ 2 * (p j + m k) := by
        nlinarith [sq_nonneg (√(p j) - √(m k))]
      calc (o j k * (√(p j) + √(m k))) ^ 2 = o j k ^ 2 * (√(p j) + √(m k)) ^ 2 := by ring
        _ ≤ o j k ^ 2 * (2 * (p j + m k)) := mul_le_mul_of_nonneg_left hab (sq_nonneg _)
        _ = _ := by ring
    have eA : ∑ j, ∑ k, 2 * p j * o j k ^ 2 = 2 * ∑ j, p j * ∑ k, o j k ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
    have eB : ∑ j, ∑ k, 2 * m k * o j k ^ 2 = 2 * ∑ k, m k * ∑ j, o j k ^ 2 := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun k _ => by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
    have hA : ∑ j, p j * ∑ k, o j k ^ 2 ≤ 1 :=
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hrow j) (hp j)).trans
        (by simp [hp1])
    have hB : ∑ k, m k * ∑ j, o j k ^ 2 ≤ 1 :=
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hcol k) (hm k)).trans
        (by simp [hm1])
    calc ∑ j, ∑ k, (o j k * (√(p j) + √(m k))) ^ 2
        ≤ ∑ j, ∑ k, (2 * p j * o j k ^ 2 + 2 * m k * o j k ^ 2) :=
          sum_le_sum fun j _ => sum_le_sum fun k _ => hpt j k
      _ = 2 * ∑ j, p j * ∑ k, o j k ^ 2 + 2 * ∑ k, m k * ∑ j, o j k ^ 2 := by
          rw [← eA, ← eB, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => sum_add_distrib
      _ ≤ 4 := by linarith
  have hS : ∑ x : ι × ι, (o x.1 x.2 * (√(p x.1) + √(m x.2))) ^ 2 ≤ 4 :=
    (Fintype.sum_prod_type' fun j k => (o j k * (√(p j) + √(m k))) ^ 2).trans_le hS'
  rw [hL]
  calc _ ≤ _ := hCS
    _ ≤ (∑ j, ∑ k, e j k ^ 2 * (√(p j) - √(m k)) ^ 2) * 4 := by
        rw [hF]
        exact mul_le_mul_of_nonneg_left hS
          (sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = _ := by ring

theorem sq_trace_le_overlap {U V P M O : Matrix ι ι ℝ} (hU : U ∈ Matrix.unitaryGroup ι ℝ)
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) {p m : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hm : ∀ k, 0 ≤ m k)
    (hp1 : ∑ j, p j = 1) (hm1 : ∑ k, m k = 1) (hO : IsSelfAdjointContraction O)
    (hP : ∀ a b, P a b = ∑ j, p j * (U a j * U b j))
    (hM : ∀ a b, M a b = ∑ k, m k * (V a k * V b k)) :
    trace (O * (P - M)) ^ 2 ≤
      4 * ∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * (√(p j) - √(m k)) ^ 2 := by
  have hrow : ∀ j, ∑ k, (∑ a, ∑ b, U a j * O a b * V b k) ^ 2 ≤ 1 := by
    intro j
    have h1 : ∀ k, ∑ a, ∑ b, U a j * O a b * V b k = ∑ b, V b k * ∑ a, O b a * U a j := by
      intro k
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [hO.1 b a]; ring
    simp only [h1]
    rw [sum_sq_sum_mul_of_mem_unitaryGroup hV]
    calc ∑ b, (∑ a, O b a * U a j) ^ 2 ≤ ∑ a, U a j ^ 2 := hO.2 _
      _ = 1 := by simpa [sq] using sum_mul_col_of_mem_unitaryGroup hU j j
  have hcol : ∀ k, ∑ j, (∑ a, ∑ b, U a j * O a b * V b k) ^ 2 ≤ 1 := by
    intro k
    have h1 : ∀ j, ∑ a, ∑ b, U a j * O a b * V b k = ∑ a, U a j * ∑ b, O a b * V b k := by
      intro j
      simp only [mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    simp only [h1]
    rw [sum_sq_sum_mul_of_mem_unitaryGroup hU]
    calc ∑ a, (∑ b, O a b * V b k) ^ 2 ≤ ∑ b, V b k ^ 2 := hO.2 _
      _ = 1 := by simpa [sq] using sum_mul_col_of_mem_unitaryGroup hV k k
  rw [trace_mul_sub_eq hU hV hP hM]
  exact sq_sum_le_of_rows_cols hp hm hp1 hm1 (fun j k => ∑ a, U a j * V a k)
    (fun j k => ∑ a, ∑ b, U a j * O a b * V b k) hrow hcol

omit [DecidableEq ι] in
theorem IsDensityMatrix.mixture {P Q : Matrix ι ι ℝ} (hP : IsDensityMatrix P)
    (hQ : IsDensityMatrix Q) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsDensityMatrix (t • P + (1 - t) • Q) := by
  refine ⟨(hP.1.smul ht0).add (hQ.1.smul (by linarith)), ?_⟩
  rw [trace_add, trace_smul, trace_smul, hP.2, hQ.2, smul_eq_mul, smul_eq_mul]
  ring

theorem entropy_mixture_ge_of_spectral {P Q M O U W V : Matrix ι ι ℝ}
    (hU : U ∈ Matrix.unitaryGroup ι ℝ) (hW : W ∈ Matrix.unitaryGroup ι ℝ)
    (hV : V ∈ Matrix.unitaryGroup ι ℝ) {p q m : ι → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hm : ∀ k, 0 ≤ m k) (hp1 : ∑ j, p j = 1)
    (hq1 : ∑ j, q j = 1) (hm1 : ∑ k, m k = 1)
    (hP : ∀ a b, P a b = ∑ j, p j * (U a j * U b j))
    (hQ : ∀ a b, Q a b = ∑ j, q j * (W a j * W b j))
    (hM : ∀ a b, M a b = ∑ k, m k * (V a k * V b k)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hMPQ : ∀ a b, M a b = t * P a b + (1 - t) * Q a b) (hO : IsSelfAdjointContraction O) :
    t / 4 * trace (O * (P - M)) ^ 2 + (1 - t) / 4 * trace (O * (Q - M)) ^ 2 ≤
      ∑ k, negMulLog (m k) - t * ∑ j, negMulLog (p j) - (1 - t) * ∑ j, negMulLog (q j) := by
  have qM : ∀ k, ∑ a, ∑ b, V a k * M a b * V b k = m k := by
    intro k
    rw [quadratic_eq_sum_sq hM]
    simp [sum_mul_col_of_mem_unitaryGroup hV]
  have qsplit : ∀ k, ∑ a, ∑ b, V a k * M a b * V b k =
      t * ∑ a, ∑ b, V a k * P a b * V b k + (1 - t) * ∑ a, ∑ b, V a k * Q a b * V b k := by
    intro k
    calc ∑ a, ∑ b, V a k * M a b * V b k = ∑ a, ∑ b, (t * (V a k * P a b * V b k) +
          (1 - t) * (V a k * Q a b * V b k)) :=
          sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hMPQ]; ring
      _ = _ := by simp only [sum_add_distrib, mul_sum]
  have qP : ∀ k, ∑ a, ∑ b, V a k * P a b * V b k = ∑ j, (∑ a, U a j * V a k) ^ 2 * p j := by
    intro k
    rw [quadratic_eq_sum_sq hP]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have qQ : ∀ k, ∑ a, ∑ b, V a k * Q a b * V b k = ∑ j, (∑ a, W a j * V a k) ^ 2 * q j := by
    intro k
    rw [quadratic_eq_sum_sq hQ]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hk : ∀ k, m k = t * ∑ j, (∑ a, U a j * V a k) ^ 2 * p j +
      (1 - t) * ∑ j, (∑ a, W a j * V a k) ^ 2 * q j := by
    intro k
    rw [← qM, qsplit, qP, qQ]
  have hsP : ∀ j k, m k = 0 → (∑ a, U a j * V a k) ^ 2 * p j = 0 := by
    intro j k h0
    have hnP : 0 ≤ ∑ j, (∑ a, U a j * V a k) ^ 2 * p j :=
      sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hp j)
    have hnQ : 0 ≤ ∑ j, (∑ a, W a j * V a k) ^ 2 * q j :=
      sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hq j)
    have hz : ∑ j, (∑ a, U a j * V a k) ^ 2 * p j = 0 := by
      have := hk k
      rw [h0] at this
      nlinarith [mul_nonneg (sub_pos.mpr ht1).le hnQ, mul_nonneg ht0.le hnP]
    exact (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hp j)).mp hz j
      (mem_univ j)
  have hsQ : ∀ j k, m k = 0 → (∑ a, W a j * V a k) ^ 2 * q j = 0 := by
    intro j k h0
    have hnP : 0 ≤ ∑ j, (∑ a, U a j * V a k) ^ 2 * p j :=
      sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hp j)
    have hnQ : 0 ≤ ∑ j, (∑ a, W a j * V a k) ^ 2 * q j :=
      sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hq j)
    have hz : ∑ j, (∑ a, W a j * V a k) ^ 2 * q j = 0 := by
      have := hk k
      rw [h0] at this
      nlinarith [mul_nonneg (sub_pos.mpr ht1).le hnQ, mul_nonneg ht0.le hnP]
    exact (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (sq_nonneg _) (hq j)).mp hz j
      (mem_univ j)
  have iP := sum_overlap_bregman hU hV hp1 hm1
  have iQ := sum_overlap_bregman hW hV hq1 hm1
  have lP := (sq_trace_le_overlap hU hV hp hm hp1 hm1 hO hP hM).trans
    (mul_le_mul_of_nonneg_left (sum_overlap_sqrt_le_bregman hp hm hsP) (by norm_num))
  have lQ := (sq_trace_le_overlap hW hV hq hm hq1 hm1 hO hQ hM).trans
    (mul_le_mul_of_nonneg_left (sum_overlap_sqrt_le_bregman hq hm hsQ) (by norm_num))
  have hgap : t * (∑ j, ∑ k, (∑ a, U a j * V a k) ^ 2 * bregman (p j) (m k)) +
      (1 - t) * (∑ j, ∑ k, (∑ a, W a j * V a k) ^ 2 * bregman (q j) (m k)) =
      ∑ k, negMulLog (m k) - t * ∑ j, negMulLog (p j) - (1 - t) * ∑ j, negMulLog (q j) := by
    rw [iP, iQ]
    have hmm : ∑ k, m k * Real.log (m k) = t * ∑ k, (∑ j, (∑ a, U a j * V a k) ^ 2 * p j) *
        Real.log (m k) + (1 - t) * ∑ k, (∑ j, (∑ a, W a j * V a k) ^ 2 * q j) *
        Real.log (m k) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [hk k]; ring
    simp only [negMulLog, neg_mul, sum_neg_distrib]
    linarith
  rw [← hgap]
  nlinarith [mul_le_mul_of_nonneg_left lP ht0.le,
    mul_le_mul_of_nonneg_left lQ (sub_pos.mpr ht1).le]

theorem entropy_mixture_ge {P Q O : Matrix ι ι ℝ} (hP : IsDensityMatrix P)
    (hQ : IsDensityMatrix Q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hO : IsSelfAdjointContraction O) :
    t / 4 * trace (O * (P - (t • P + (1 - t) • Q))) ^ 2 +
        (1 - t) / 4 * trace (O * (Q - (t • P + (1 - t) • Q))) ^ 2 ≤
      vonNeumannEntropy (t • P + (1 - t) • Q) - t * vonNeumannEntropy P -
        (1 - t) * vonNeumannEntropy Q := by
  have hM := hP.mixture hQ ht0.le ht1.le
  rw [vonNeumannEntropy_eq hM.1.1, vonNeumannEntropy_eq hP.1.1, vonNeumannEntropy_eq hQ.1.1]
  exact entropy_mixture_ge_of_spectral (mem_unitaryGroup_eigenvectorUnitary hP.1.1)
    (mem_unitaryGroup_eigenvectorUnitary hQ.1.1) (mem_unitaryGroup_eigenvectorUnitary hM.1.1)
    hP.eigenvalues_nonneg hQ.eigenvalues_nonneg hM.eigenvalues_nonneg hP.sum_eigenvalues
    hQ.sum_eigenvalues hM.sum_eigenvalues (entry_eq_sum_eigenvalues hP.1.1)
    (entry_eq_sum_eigenvalues hQ.1.1) (entry_eq_sum_eigenvalues hM.1.1) ht0 ht1
    (fun a b => by simp) hO

theorem entropy_midpoint_ge {P Q O : Matrix ι ι ℝ} (hP : IsDensityMatrix P)
    (hQ : IsDensityMatrix Q) (hO : IsSelfAdjointContraction O) :
    trace (O * (P - Q)) ^ 2 / 16 ≤
      vonNeumannEntropy ((2⁻¹ : ℝ) • P + (2⁻¹ : ℝ) • Q) - 2⁻¹ * vonNeumannEntropy P -
        2⁻¹ * vonNeumannEntropy Q := by
  have h := entropy_mixture_ge hP hQ (t := 2⁻¹) (by norm_num) (by norm_num) hO
  rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] at h
  have e1 : P - ((2⁻¹ : ℝ) • P + (2⁻¹ : ℝ) • Q) = (2⁻¹ : ℝ) • (P - Q) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have e2 : Q - ((2⁻¹ : ℝ) • P + (2⁻¹ : ℝ) • Q) = (-2⁻¹ : ℝ) • (P - Q) := by
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e1, e2, Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul,
    smul_eq_mul] at h
  linarith [h]

end B0088

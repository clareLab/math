module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace B0172

open Real

theorem le_quadratic_of_mem_Icc {d α β r c : ℝ} (hd : 0 ≤ d) (hα : α ≤ r) (hβ : r ≤ β)
    (hcα : c ≤ 415 / 1000 * α - d * α ^ 2) (hcβ : c ≤ 415 / 1000 * β - d * β ^ 2) :
    c ≤ 415 / 1000 * r - d * r ^ 2 := by
  have key : (β - α) * c ≤ (β - α) * (415 / 1000 * r - d * r ^ 2) := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hβ) (sub_nonneg.2 hα))
      (mul_nonneg hd (sub_nonneg.2 (hα.trans hβ))),
      mul_le_mul_of_nonneg_left hcα (sub_nonneg.2 hβ),
      mul_le_mul_of_nonneg_left hcβ (sub_nonneg.2 hα)]
  rcases eq_or_lt_of_le (hα.trans hβ) with h | h
  · rw [le_antisymm (hβ.trans_eq h.symm) hα]
    exact hcα
  · exact le_of_mul_le_mul_left key (sub_pos.2 h)

theorem quadratic_le_of_le {d t x : ℝ} (hs : d * (t + x) ≤ 415 / 1000) (hx : t ≤ x) :
    415 / 1000 * t - d * t ^ 2 ≤ 415 / 1000 * x - d * x ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hs)]

theorem le_of_le_chord {d s K r δ : ℝ} (hs : d * s = 415 / 1000)
    (hK : K * (s + 2 / 5) = 2 / 5 * d) (hs0 : 0 < s) (hK0 : 0 < K) (hKd : K ≤ d)
    (hr : 2 / 5 ≤ r) (hδ0 : 0 ≤ δ) (hδ : 415 / 1000 * r - d * r ^ 2 ≤ δ) :
    K * (s ^ 2 - r ^ 2) ≤ δ := by
  rcases le_or_gt r s with h | h
  · have e : 415 / 1000 * r - d * r ^ 2 - K * (s ^ 2 - r ^ 2) =
        (s - r) * (d - K) * (r - 2 / 5) := by
      linear_combination (-r) * hs + (r - s) * hK
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hKd)) (sub_nonneg.2 hr)]
  · nlinarith [mul_pos hK0 (mul_pos (sub_pos.2 h) (show 0 < s + r by linarith))]

theorem sum_tail_le {m : ℕ} {a K c : ℝ} {f q : Fin (m + 1) → ℝ}
    (h : ∀ i, c ≤ K * f i ^ 2 + (q i - a * f i ^ 2)) :
    ((m : ℝ) + 1) * c ≤ K * ∑ i, f i ^ 2 + (∑ i, q i - a * ∑ i, f i ^ 2) := by
  have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  push_cast at h1
  exact h1

theorem lt_of_mass_inequality {r L : ℝ} (hL : L ≤ 8 / 9)
    (h : (1 - L) * (415 / 1000 - 734 / 1000 * r) ≤ 116 / 1000 * r) : 23 / 100 < r := by
  by_contra h'
  push Not at h'
  nlinarith [mul_nonneg (show 0 ≤ 1 - L - 1 / 9 by linarith)
    (show 0 ≤ 415 / 1000 - 734 / 1000 * r by linarith)]

theorem sq_lt_of_product_le {r t L : ℝ} (ht : 0 < t) (hL : 2 * r ^ 2 ≤ L)
    (hc : (r ^ 2 - t ^ 2) * (L - 2 * t ^ 2) ≤ 88 * t ^ 2 / π ^ 2) :
    (r ^ 2 - t ^ 2) * (L - 2 * t ^ 2) < 9 * t ^ 2 ∧ r ^ 2 < t ^ 2 + 215 / 100 * t := by
  have hpi : 88 / π ^ 2 < 9 := by
    have := Real.pi_gt_d2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hIII : (r ^ 2 - t ^ 2) * (L - 2 * t ^ 2) < 9 * t ^ 2 := by
    refine hc.trans_lt ?_
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hpi (pow_pos ht 2)
  refine ⟨hIII, ?_⟩
  by_contra h
  push Not at h
  have h' : 215 / 100 * t ≤ r ^ 2 - t ^ 2 := by linarith
  have h1 : 0 ≤ r ^ 2 - t ^ 2 := by linarith
  have h2 : 2 * (r ^ 2 - t ^ 2) ≤ L - 2 * t ^ 2 := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 h1
  nlinarith [mul_le_mul h' h' (by linarith) h1, pow_pos ht 2]

theorem lt_of_product_lt {r t L : ℝ} (ht : 0 < t) (hr : 23 / 100 < r)
    (h1 : r ^ 2 < t ^ 2 + 215 / 100 * t)
    (hI : (1 - L) * (415 / 1000 - 734 / 1000 * r) ≤ 116 / 1000 * r)
    (hIII : (r ^ 2 - t ^ 2) * (L - 2 * t ^ 2) < 9 * t ^ 2) : 6 / 100 < t := by
  by_contra h
  push Not at h
  have ht2 : t ^ 2 ≤ 36 / 10000 := by nlinarith
  have h2 : r ^ 2 < 1326 / 10000 := by nlinarith
  have h3 : r < 36415 / 100000 := by nlinarith
  have h4 : 7 / 10 < L := by
    by_contra h'
    push Not at h'
    nlinarith [mul_nonneg (show 0 ≤ 1 - L - 3 / 10 by linarith)
      (show 0 ≤ 415 / 1000 - 734 / 1000 * r by linarith)]
  have hA : 493 / 10000 ≤ r ^ 2 - t ^ 2 := by nlinarith
  have hB : 6928 / 10000 ≤ L - 2 * t ^ 2 := by linarith
  nlinarith [mul_le_mul hA hB (by norm_num) (by linarith)]

theorem chord_sum_le {a d s K r₀ r₁ r₂ r₃ p₀ p₁ p₂ p₃ : ℝ} (hd : d = a - 15 / 100)
    (hs : d * s = 415 / 1000) (hK : K * (s + 2 / 5) = 2 / 5 * d) (hs0 : 0 < s) (hK0 : 0 < K)
    (hKd : K ≤ d) (h0 : 2 / 5 ≤ r₀) (h1 : 2 / 5 ≤ r₁) (h2 : 2 / 5 ≤ r₂) (h3 : 2 / 5 ≤ r₃)
    (ha₀ : a * r₀ ^ 2 ≤ p₀) (ha₁ : a * r₁ ^ 2 ≤ p₁) (ha₂ : a * r₂ ^ 2 ≤ p₂)
    (ha₃ : a * r₃ ^ 2 ≤ p₃)
    (hb₀ : 415 / 1000 * r₀ + 15 / 100 * r₀ ^ 2 ≤ p₀)
    (hb₁ : 415 / 1000 * r₁ + 15 / 100 * r₁ ^ 2 ≤ p₁)
    (hb₂ : 415 / 1000 * r₂ + 15 / 100 * r₂ ^ 2 ≤ p₂)
    (hb₃ : 415 / 1000 * r₃ + 15 / 100 * r₃ ^ 2 ≤ p₃) :
    K * (4 * s ^ 2 - (r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2)) ≤
      (p₀ - a * r₀ ^ 2) + (p₁ - a * r₁ ^ 2) + (p₂ - a * r₂ ^ 2) + (p₃ - a * r₃ ^ 2) := by
  subst hd
  have e0 := le_of_le_chord (r := r₀) (δ := p₀ - a * r₀ ^ 2) hs hK hs0 hK0 hKd h0
    (by linarith) (by linarith)
  have e1 := le_of_le_chord (r := r₁) (δ := p₁ - a * r₁ ^ 2) hs hK hs0 hK0 hKd h1
    (by linarith) (by linarith)
  have e2 := le_of_le_chord (r := r₂) (δ := p₂ - a * r₂ ^ 2) hs hK hs0 hK0 hKd h2
    (by linarith) (by linarith)
  have e3 := le_of_le_chord (r := r₃) (δ := p₃ - a * r₃ ^ 2) hs hK hs0 hK0 hKd h3
    (by linarith) (by linarith)
  linarith

theorem le_two_fifths_of_cell_bounds {m : ℕ} {a r₀ r₁ r₂ r₃ p₀ p₁ p₂ p₃ t : ℝ}
    {f q : Fin (m + 1) → ℝ} (ha : a = if m = 0 then 929 / 1000 else 884 / 1000)
    (h01 : r₁ ≤ r₀) (h12 : r₂ ≤ r₁) (h23 : r₃ ≤ r₂) (hf3 : ∀ i, f i ≤ r₃)
    (hft : ∀ i, t ≤ f i) (hf0 : ∀ i, f i ≤ f 0) (ht : 0 < t)
    (hsr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + ∑ i, f i ^ 2 = 1)
    (hsp : p₀ + p₁ + p₂ + p₃ + ∑ i, q i = 1)
    (ha₀ : a * r₀ ^ 2 ≤ p₀) (ha₁ : a * r₁ ^ 2 ≤ p₁) (ha₂ : a * r₂ ^ 2 ≤ p₂)
    (ha₃ : a * r₃ ^ 2 ≤ p₃)
    (hb₀ : 415 / 1000 * r₀ + 15 / 100 * r₀ ^ 2 ≤ p₀)
    (hb₁ : 415 / 1000 * r₁ + 15 / 100 * r₁ ^ 2 ≤ p₁)
    (hb₂ : 415 / 1000 * r₂ + 15 / 100 * r₂ ^ 2 ≤ p₂)
    (hb₃ : 415 / 1000 * r₃ + 15 / 100 * r₃ ^ 2 ≤ p₃)
    (hbq : ∀ i, 415 / 1000 * f i + 15 / 100 * f i ^ 2 ≤ q i)
    (hr : r₂ ^ 2 < t ^ 2 + 215 / 100 * t) : r₃ ≤ 2 / 5 := by
  by_contra h
  push Not at h
  have hfpos : ∀ i, 0 < f i := fun i ↦ ht.trans_le (hft i)
  have hr₃ : 0 < r₃ := (hfpos 0).trans_le (hf3 0)
  have ht072 : 72 / 1000 < t := by
    by_contra h'
    push Not at h'
    have hr2 : 2 / 5 < r₂ := h.trans_le h23
    linarith [mul_lt_mul'' hr2 hr2 (by norm_num) (by norm_num),
      mul_le_mul_of_nonneg_left h' ht.le]
  have hfle : ∀ i, f i ≤ 45 / 100 := by
    intro i
    have h1 : f 0 ^ 2 ≤ ∑ j, f j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (f j)) (Finset.mem_univ 0)
    have h2 : 5 * f 0 ^ 2 ≤ 1 := by
      linarith [pow_le_pow_left₀ (hfpos 0).le (hf3 0) 2, pow_le_pow_left₀ hr₃.le h23 2,
        pow_le_pow_left₀ (hr₃.le.trans h23) h12 2,
        pow_le_pow_left₀ ((hr₃.le.trans h23).trans h12) h01 2]
    by_contra h'
    push Not at h'
    have h3 : 45 / 100 < f 0 := h'.trans_le (hf0 i)
    linarith [mul_lt_mul'' h3 h3 (by norm_num) (by norm_num)]
  have hsum : (p₀ - a * r₀ ^ 2) + (p₁ - a * r₁ ^ 2) + (p₂ - a * r₂ ^ 2) + (p₃ - a * r₃ ^ 2) +
      (∑ i, q i - a * ∑ i, f i ^ 2) = 1 - a := by
    linear_combination hsp - a * hsr
  have hKT : ∀ K : ℝ, K * (r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) = K - K * ∑ i, f i ^ 2 :=
    fun K ↦ by linear_combination K * hsr
  have htl : ∀ {d K : ℝ}, d = a - 15 / 100 → 0 ≤ d → 0 ≤ K →
      415 / 1000 * (7 / 100) - d * (7 / 100) ^ 2 ≤
        415 / 1000 * (45 / 100) - d * (45 / 100) ^ 2 →
      ((m : ℝ) + 1) * (K * (49 / 10000) + (415 / 1000 * (7 / 100) - d * (7 / 100) ^ 2)) ≤
        K * ∑ i, f i ^ 2 + (∑ i, q i - a * ∑ i, f i ^ 2) := by
    intro d K hd hd0 hK0 h45
    refine sum_tail_le fun i ↦ ?_
    have h07 : 7 / 100 ≤ f i := by linarith [hft i]
    have h1 := le_quadratic_of_mem_Icc hd0 h07 (hfle i) le_rfl h45
    have h2 : 49 / 10000 ≤ f i ^ 2 := by
      linarith [mul_le_mul h07 h07 (by norm_num) (by linarith)]
    have h3 : 415 / 1000 * f i - d * f i ^ 2 ≤ q i - a * f i ^ 2 := by
      rw [hd]
      linarith [hbq i]
    linarith [mul_le_mul_of_nonneg_left h2 hK0]
  have hh : ∀ x, x = r₃ ∨ x = r₂ ∨ x = r₁ ∨ x = r₀ → 2 / 5 ≤ x := by
    rintro x (rfl | rfl | rfl | rfl) <;> linarith
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have ha' : a = 929 / 1000 := by simp [ha, hm]
    subst ha'
    have h1 := chord_sum_le (d := 779 / 1000) (s := 415 / 779) (K := 606841 / 1816500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp))
      ha₀ ha₁ ha₂ ha₃ hb₀ hb₁ hb₂ hb₃
    have h2 := htl (d := 779 / 1000) (K := 606841 / 1816500) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have hm0 : (m : ℝ) = 0 := by exact_mod_cast hm
    rw [hm0] at h2
    have h3 := hKT (606841 / 1816500)
    norm_num at h1 h2 h3 hsum
    linarith
  · have ha' : a = 884 / 1000 := by simp [ha, hm.ne']
    subst ha'
    have h1 := chord_sum_le (d := 734 / 1000) (s := 415 / 734) (K := 134689 / 442875)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp)) (hh _ (by simp))
      ha₀ ha₁ ha₂ ha₃ hb₀ hb₁ hb₂ hb₃
    have h2 := htl (d := 734 / 1000) (K := 134689 / 442875) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h3 := hKT (134689 / 442875)
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h4 : 2 * (134689 / 442875 * (49 / 10000) + (415 / 1000 * (7 / 100) -
        734 / 1000 * (7 / 100) ^ 2)) ≤ ((m : ℝ) + 1) * (134689 / 442875 * (49 / 10000) +
          (415 / 1000 * (7 / 100) - 734 / 1000 * (7 / 100) ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    norm_num at h1 h2 h3 h4 hsum
    linarith

theorem le_tangent_of_sq_lt {r t : ℝ} (ht : 6 / 100 < t) (ht' : t < 12 / 100)
    (h : r ^ 2 < t ^ 2 + 215 / 100 * t) : r ≤ 4521 / 10000 + 2511 / 1000 * (t - 9 / 100) := by
  have h1 : r ^ 2 < (4521 / 10000 + 2511 / 1000 * (t - 9 / 100)) ^ 2 := by
    nlinarith [sq_nonneg (t - 9 / 100), mul_pos (show 0 < t by linarith) (sub_pos.2 ht')]
  exact (lt_of_pow_lt_pow_left₀ 2 (by linarith) h1).le

theorem false_of_five_cell_bounds {t r₂ r₃ x δ₂ δ₃ δx : ℝ} (ht : 6 / 100 < t)
    (hr₂ : 23 / 100 < r₂) (hr₂t : r₂ ^ 2 < t ^ 2 + 215 / 100 * t) (hr₃ : t ≤ r₃)
    (hr₃' : r₃ ≤ 2 / 5) (hx : t ≤ x) (hx' : x ≤ 2 / 5) (hδ₂0 : 0 ≤ δ₂)
    (h₂ : 415 / 1000 * r₂ - 779 / 1000 * r₂ ^ 2 ≤ δ₂)
    (h₃ : 415 / 1000 * r₃ - 779 / 1000 * r₃ ^ 2 ≤ δ₃)
    (hδx : 415 / 1000 * x - 779 / 1000 * x ^ 2 ≤ δx) (hsum : δ₂ + δ₃ + δx ≤ 71 / 1000) :
    False := by
  by_cases h12 : 12 / 100 ≤ t
  · have h1 := le_quadratic_of_mem_Icc (d := 779 / 1000) (α := 12 / 100) (β := 2 / 5)
      (c := 415 / 1000 * (12 / 100) - 779 / 1000 * (12 / 100) ^ 2) (by norm_num)
      (h12.trans hr₃) hr₃' le_rfl (by norm_num)
    have h2 := le_quadratic_of_mem_Icc (d := 779 / 1000) (α := 12 / 100) (β := 2 / 5)
      (c := 415 / 1000 * (12 / 100) - 779 / 1000 * (12 / 100) ^ 2) (by norm_num)
      (h12.trans hx) hx' le_rfl (by norm_num)
    linarith
  · push Not at h12
    have hu := le_tangent_of_sq_lt ht h12 hr₂t
    have h3 := quadratic_le_of_le (d := 779 / 1000) (by linarith) hr₃
    have h4 := quadratic_le_of_le (d := 779 / 1000) (by linarith) hx
    have h5 := quadratic_le_of_le (d := 779 / 1000) (t := 6 / 100) (by linarith) ht.le
    have h6 := le_quadratic_of_mem_Icc (d := 779 / 1000) (by norm_num) hr₂.le hu
      (min_le_left _ _) (min_le_right _ _)
    rw [min_def] at h6
    split_ifs at h6
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.le) (sub_nonneg.2 h12.le)]

theorem false_of_six_cell_bounds {t r₂ r₃ x y δ₂ δ₃ δx δy : ℝ} (ht : 6 / 100 < t)
    (hr₂ : 23 / 100 < r₂) (hr₂t : r₂ ^ 2 < t ^ 2 + 215 / 100 * t) (hr₃ : t ≤ r₃)
    (hr₃' : r₃ ≤ 2 / 5) (hx : t ≤ x) (hx' : x ≤ 2 / 5) (hy : t ≤ y) (hy' : y ≤ 2 / 5)
    (hδ₂0 : 0 ≤ δ₂) (h₂ : 415 / 1000 * r₂ - 734 / 1000 * r₂ ^ 2 ≤ δ₂)
    (h₃ : 415 / 1000 * r₃ - 734 / 1000 * r₃ ^ 2 ≤ δ₃)
    (hδx : 415 / 1000 * x - 734 / 1000 * x ^ 2 ≤ δx)
    (hδy : 415 / 1000 * y - 734 / 1000 * y ^ 2 ≤ δy)
    (hsum : δ₂ + δ₃ + δx + δy ≤ 116 / 1000) : False := by
  by_cases h12 : 12 / 100 ≤ t
  · have h1 := le_quadratic_of_mem_Icc (d := 734 / 1000) (α := 12 / 100) (β := 2 / 5)
      (c := 415 / 1000 * (12 / 100) - 734 / 1000 * (12 / 100) ^ 2) (by norm_num)
      (h12.trans hr₃) hr₃' le_rfl (by norm_num)
    have h2 := le_quadratic_of_mem_Icc (d := 734 / 1000) (α := 12 / 100) (β := 2 / 5)
      (c := 415 / 1000 * (12 / 100) - 734 / 1000 * (12 / 100) ^ 2) (by norm_num)
      (h12.trans hx) hx' le_rfl (by norm_num)
    have h2' := le_quadratic_of_mem_Icc (d := 734 / 1000) (α := 12 / 100) (β := 2 / 5)
      (c := 415 / 1000 * (12 / 100) - 734 / 1000 * (12 / 100) ^ 2) (by norm_num)
      (h12.trans hy) hy' le_rfl (by norm_num)
    linarith
  · push Not at h12
    have hu := le_tangent_of_sq_lt ht h12 hr₂t
    have h3 := quadratic_le_of_le (d := 734 / 1000) (by linarith) hr₃
    have h4 := quadratic_le_of_le (d := 734 / 1000) (by linarith) hx
    have h4' := quadratic_le_of_le (d := 734 / 1000) (by linarith) hy
    have h5 := quadratic_le_of_le (d := 734 / 1000) (t := 6 / 100) (by linarith) ht.le
    have h6 := le_quadratic_of_mem_Icc (d := 734 / 1000) (by norm_num) hr₂.le hu
      (min_le_left _ _) (min_le_right _ _)
    rw [min_def] at h6
    split_ifs at h6
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.le) (sub_nonneg.2 h12.le)]

theorem false_of_cell_bounds {m : ℕ} {a r₀ r₁ r₂ r₃ p₀ p₁ p₂ p₃ : ℝ}
    {f q : Fin (m + 1) → ℝ} (ha : a = if m = 0 then 929 / 1000 else 884 / 1000)
    (h01 : r₁ ≤ r₀) (h12 : r₂ ≤ r₁) (h23 : r₃ ≤ r₂) (hf3 : ∀ i, f i ≤ r₃)
    (hft : ∀ i, f (Fin.last m) ≤ f i) (hf0 : ∀ i, f i ≤ f 0) (ht : 0 < f (Fin.last m))
    (hr₀ : r₀ ≤ 2 / 3) (hsr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + ∑ i, f i ^ 2 = 1)
    (hsp : p₀ + p₁ + p₂ + p₃ + ∑ i, q i = 1)
    (ha₀ : a * r₀ ^ 2 ≤ p₀) (ha₁ : a * r₁ ^ 2 ≤ p₁) (ha₂ : a * r₂ ^ 2 ≤ p₂)
    (ha₃ : a * r₃ ^ 2 ≤ p₃) (haq : ∀ i, a * f i ^ 2 ≤ q i)
    (hb₀ : 415 / 1000 * r₀ + 15 / 100 * r₀ ^ 2 ≤ p₀)
    (hb₁ : 415 / 1000 * r₁ + 15 / 100 * r₁ ^ 2 ≤ p₁)
    (hb₂ : 415 / 1000 * r₂ + 15 / 100 * r₂ ^ 2 ≤ p₂)
    (hb₃ : 415 / 1000 * r₃ + 15 / 100 * r₃ ^ 2 ≤ p₃)
    (hbq : ∀ i, 415 / 1000 * f i + 15 / 100 * f i ^ 2 ≤ q i)
    (hc : (r₂ ^ 2 - f (Fin.last m) ^ 2) * (r₀ ^ 2 + r₁ ^ 2 - 2 * f (Fin.last m) ^ 2) ≤
      88 * f (Fin.last m) ^ 2 / π ^ 2) : False := by
  obtain ⟨t, htd⟩ : ∃ t, t = f (Fin.last m) := ⟨_, rfl⟩
  rw [← htd] at hft ht hc
  have hfpos : ∀ i, 0 < f i := fun i ↦ ht.trans_le (hft i)
  have hr₃ : 0 < r₃ := (hfpos 0).trans_le (hf3 0)
  have hr₂ : 0 < r₂ := hr₃.trans_le h23
  have hr₁ : 0 < r₁ := hr₂.trans_le h12
  have ha1 : 884 / 1000 ≤ a := by rw [ha]; split_ifs <;> norm_num
  have htail : (415 / 1000 + 15 / 100 * r₂) * ∑ i, f i ^ 2 ≤ r₂ * ∑ i, q i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h2 : f i ≤ r₂ := (hf3 i).trans h23
    linarith [mul_le_mul_of_nonneg_left (hbq i) hr₂.le,
      mul_le_mul_of_nonneg_left h2 (hfpos i).le]
  have hI' : (1 - (r₀ ^ 2 + r₁ ^ 2)) * (415 / 1000 - 734 / 1000 * r₂) ≤ 116 / 1000 * r₂ := by
    have h3 : 415 / 1000 * r₃ ^ 2 + 15 / 100 * r₂ * r₃ ^ 2 ≤ r₂ * p₃ := by
      linarith [mul_le_mul_of_nonneg_left hb₃ hr₂.le,
        mul_le_mul_of_nonneg_left h23 hr₃.le]
    have h2 : 415 / 1000 * r₂ ^ 2 + 15 / 100 * r₂ * r₂ ^ 2 ≤ r₂ * p₂ := by
      linarith [mul_le_mul_of_nonneg_left hb₂ hr₂.le]
    have h4 : r₂ * (p₂ + p₃ + ∑ i, q i) ≤ r₂ * (1 - a * (r₀ ^ 2 + r₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hr₂.le
    have h5 : 0 ≤ r₂ * (r₀ ^ 2 + r₁ ^ 2) * (a - 884 / 1000) :=
      mul_nonneg (mul_nonneg hr₂.le (by positivity)) (sub_nonneg.2 ha1)
    have h6 : 1 - (r₀ ^ 2 + r₁ ^ 2) = r₂ ^ 2 + r₃ ^ 2 + ∑ i, f i ^ 2 := by linarith
    have h7 : r₂ * (r₀ ^ 2 + r₁ ^ 2) = r₂ - r₂ * (r₂ ^ 2 + r₃ ^ 2 + ∑ i, f i ^ 2) := by
      linear_combination (-r₂) * h6
    rw [h6]
    linarith
  have hL89 : r₀ ^ 2 + r₁ ^ 2 ≤ 8 / 9 := by
    linarith [pow_le_pow_left₀ hr₁.le h01 2, pow_le_pow_left₀ (hr₁.le.trans h01) hr₀ 2]
  have hL2 : 2 * r₂ ^ 2 ≤ r₀ ^ 2 + r₁ ^ 2 := by
    linarith [pow_le_pow_left₀ hr₂.le h12 2, pow_le_pow_left₀ hr₁.le h01 2]
  have hr₂23 := lt_of_mass_inequality hL89 hI'
  obtain ⟨hIII, hIII'⟩ := sq_lt_of_product_le ht hL2 hc
  have ht06 := lt_of_product_lt ht hr₂23 hIII' hI' hIII
  have hr₃4 := le_two_fifths_of_cell_bounds ha h01 h12 h23 hf3 hft hf0 ht hsr hsp ha₀ ha₁ ha₂
    ha₃ hb₀ hb₁ hb₂ hb₃ hbq hIII'
  have hsum : (p₀ - a * r₀ ^ 2) + (p₁ - a * r₁ ^ 2) + (p₂ - a * r₂ ^ 2) + (p₃ - a * r₃ ^ 2) +
      (∑ i, q i - a * ∑ i, f i ^ 2) = 1 - a := by
    linear_combination hsp - a * hsr
  have hδ₀ : 0 ≤ p₀ - a * r₀ ^ 2 := by linarith
  have hδ₁ : 0 ≤ p₁ - a * r₁ ^ 2 := by linarith
  have hz : t ≤ r₃ := (hft 0).trans (hf3 0)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have ha' : a = 929 / 1000 := by simp [ha]
    subst ha'
    have hq : ∑ i, q i - 929 / 1000 * ∑ i, f i ^ 2 = q 0 - 929 / 1000 * f 0 ^ 2 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rw [hq] at hsum
    have h2 : 415 / 1000 * r₂ - 779 / 1000 * r₂ ^ 2 ≤ p₂ - 929 / 1000 * r₂ ^ 2 := by linarith
    have h3 : 415 / 1000 * r₃ - 779 / 1000 * r₃ ^ 2 ≤ p₃ - 929 / 1000 * r₃ ^ 2 := by linarith
    have hx : 415 / 1000 * f 0 - 779 / 1000 * f 0 ^ 2 ≤ q 0 - 929 / 1000 * f 0 ^ 2 := by
      linarith [hbq 0]
    exact false_of_five_cell_bounds ht06 hr₂23 hIII' hz hr₃4 (hft 0) ((hf3 0).trans hr₃4)
      (by linarith) h2 h3 hx (by linarith)
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have ha' : a = 884 / 1000 := by simp [ha]
    subst ha'
    have hq : ∑ i, q i - 884 / 1000 * ∑ i, f i ^ 2 =
        (q 0 - 884 / 1000 * f 0 ^ 2) + (q (Fin.succ 0) - 884 / 1000 * f (Fin.succ 0) ^ 2) +
          ∑ i : Fin m', (q i.succ.succ - 884 / 1000 * f i.succ.succ ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_succ]
      ring
    have hrest : 0 ≤ ∑ i : Fin m', (q i.succ.succ - 884 / 1000 * f i.succ.succ ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ by linarith [haq i.succ.succ]
    rw [hq] at hsum
    have h2 : 415 / 1000 * r₂ - 734 / 1000 * r₂ ^ 2 ≤ p₂ - 884 / 1000 * r₂ ^ 2 := by linarith
    have h3 : 415 / 1000 * r₃ - 734 / 1000 * r₃ ^ 2 ≤ p₃ - 884 / 1000 * r₃ ^ 2 := by linarith
    have hx : 415 / 1000 * f 0 - 734 / 1000 * f 0 ^ 2 ≤ q 0 - 884 / 1000 * f 0 ^ 2 := by
      linarith [hbq 0]
    have hy : 415 / 1000 * f (Fin.succ 0) - 734 / 1000 * f (Fin.succ 0) ^ 2 ≤
        q (Fin.succ 0) - 884 / 1000 * f (Fin.succ 0) ^ 2 := by
      linarith [hbq (Fin.succ 0)]
    exact false_of_six_cell_bounds ht06 hr₂23 hIII' hz hr₃4 (hft 0) ((hf3 0).trans hr₃4)
      (hft _) ((hf3 _).trans hr₃4) (by linarith) h2 h3 hx hy (by linarith)

theorem false_of_antitone_cell_bounds {m : ℕ} {a : ℝ} {r p : Fin (m + 5) → ℝ}
    (ha : a = if m = 0 then 929 / 1000 else 884 / 1000) (hr : Antitone r)
    (ht : 0 < r (Fin.last (m + 4))) (hr₀ : ∀ i, r i ≤ 2 / 3) (hsr : ∑ i, r i ^ 2 = 1)
    (hsp : ∑ i, p i = 1) (hap : ∀ i, a * r i ^ 2 ≤ p i)
    (hbp : ∀ i, 415 / 1000 * r i + 15 / 100 * r i ^ 2 ≤ p i)
    (hc : (r 2 ^ 2 - r (Fin.last (m + 4)) ^ 2) *
      (r 0 ^ 2 + r 1 ^ 2 - 2 * r (Fin.last (m + 4)) ^ 2) ≤
        88 * r (Fin.last (m + 4)) ^ 2 / π ^ 2) : False := by
  have e1 : r (Fin.succ 0) = r 1 := congrArg r (by simp)
  have e2 : r (Fin.succ (Fin.succ 0)) = r 2 := congrArg r (by simp)
  have el : r (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.last m))))) =
      r (Fin.last (m + 4)) := congrArg r (by simp)
  rw [← e1, ← e2, ← el] at hc
  rw [← el] at ht
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hsr hsp
  exact false_of_cell_bounds (r₀ := r 0) (r₁ := r (Fin.succ 0))
    (r₂ := r (Fin.succ (Fin.succ 0))) (r₃ := r (Fin.succ (Fin.succ (Fin.succ 0))))
    (p₀ := p 0) (p₁ := p (Fin.succ 0)) (p₂ := p (Fin.succ (Fin.succ 0)))
    (p₃ := p (Fin.succ (Fin.succ (Fin.succ 0))))
    (f := fun i ↦ r (Fin.succ (Fin.succ (Fin.succ (Fin.succ i)))))
    (q := fun i ↦ p (Fin.succ (Fin.succ (Fin.succ (Fin.succ i))))) ha
    (hr (Fin.zero_le _)) (hr (Fin.succ_le_succ_iff.2 (Fin.zero_le _)))
    (hr (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 (Fin.zero_le _))))
    (fun i ↦ hr (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2
      (Fin.succ_le_succ_iff.2 (Fin.zero_le _)))))
    (fun i ↦ hr (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2
      (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 (Fin.le_last i))))))
    (fun i ↦ hr (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2
      (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 (Fin.zero_le i))))))
    ht (hr₀ 0) (by simpa only [add_assoc] using hsr) (by simpa only [add_assoc] using hsp)
    (hap _) (hap _) (hap _) (hap _) (fun i ↦ hap _) (hbp _) (hbp _) (hbp _) (hbp _)
    (fun i ↦ hbp _) hc

end B0172

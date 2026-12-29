module

public import B0184.Lists.Choice

@[expose] public section

noncomputable section

namespace B0184

open Finset Real Classical

theorem geom_sum_le_inv {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ i ∈ range n, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq h1.ne]
  have h : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    rw [← neg_sub 1 (r ^ n), ← neg_sub 1 r, neg_div_neg_eq]
  rw [h, div_le_div_iff_of_pos_right (by linarith)]
  linarith [pow_nonneg h0 n]

theorem sum_pow_natAbs_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (F : Finset ℤ) :
    ∑ n ∈ F, r ^ n.natAbs ≤ (1 + r) / (1 - r) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ∈ F, n.natAbs < N :=
    ⟨F.sup (fun n => n.natAbs) + 1, fun n hn =>
      Nat.lt_succ_of_le (le_sup (f := fun n => n.natAbs) hn)⟩
  have hsplit : ∑ n ∈ F, r ^ n.natAbs =
      ∑ n ∈ F.filter (fun n => 0 ≤ n), r ^ n.natAbs +
        ∑ n ∈ F.filter (fun n => ¬ 0 ≤ n), r ^ n.natAbs :=
    (sum_filter_add_sum_filter_not F _ _).symm
  have hpos : ∑ n ∈ F.filter (fun n => 0 ≤ n), r ^ n.natAbs ≤ 1 / (1 - r) := by
    calc ∑ n ∈ F.filter (fun n => 0 ≤ n), r ^ n.natAbs
        = ∑ k ∈ (F.filter (fun n => 0 ≤ n)).image Int.natAbs, r ^ k := by
          rw [sum_image]
          intro a ha b hb e
          simp only [mem_coe, mem_filter] at ha hb
          omega
      _ ≤ ∑ k ∈ range N, r ^ k := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg h0 _
          intro k hk
          simp only [mem_image, mem_filter] at hk
          obtain ⟨n, ⟨hn, -⟩, rfl⟩ := hk
          exact mem_range.2 (hN n hn)
      _ ≤ 1 / (1 - r) := geom_sum_le_inv h0 h1 N
  have hneg : ∑ n ∈ F.filter (fun n => ¬ 0 ≤ n), r ^ n.natAbs ≤ r / (1 - r) := by
    calc ∑ n ∈ F.filter (fun n => ¬ 0 ≤ n), r ^ n.natAbs
        = ∑ k ∈ (F.filter (fun n => ¬ 0 ≤ n)).image (fun n => n.natAbs - 1), r * r ^ k := by
          rw [sum_image]
          · refine sum_congr rfl fun n hn => ?_
            simp only [mem_filter] at hn
            rw [← pow_succ']
            congr 1
            omega
          · intro a ha b hb e
            simp only [mem_coe, mem_filter] at ha hb
            simp only at e
            omega
      _ ≤ ∑ k ∈ range N, r * r ^ k := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
            mul_nonneg h0 (pow_nonneg h0 _)
          intro k hk
          simp only [mem_image, mem_filter] at hk
          obtain ⟨n, ⟨hn, -⟩, rfl⟩ := hk
          have := hN n hn
          exact mem_range.2 (by omega)
      _ = r * ∑ k ∈ range N, r ^ k := by rw [mul_sum]
      _ ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_le_inv h0 h1 N) h0
      _ = r / (1 - r) := by ring
  rw [hsplit]
  have : (1 + r) / (1 - r) = 1 / (1 - r) + r / (1 - r) := by ring
  linarith

theorem entropy_int_le {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} (hμ : IsLaw μ) (J : Ω → ℤ) :
    entropy μ J ≤ 1 + log 2 + log (1 + ∑ ω, μ ω * |(J ω : ℝ)|) := by
  set v := ∑ ω, μ ω * |(J ω : ℝ)| with hv
  have hv0 : 0 ≤ v := sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  rcases hv0.eq_or_lt with h0 | h0
  · have hJ : ∀ ω, 0 < μ ω → J ω = 0 := by
      intro ω hω
      have hz := (sum_eq_zero_iff_of_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (abs_nonneg _)).1
        h0.symm ω (mem_univ ω)
      rcases mul_eq_zero.1 hz with h | h
      · exact absurd h hω.ne'
      · exact_mod_cast abs_eq_zero.1 h
    rw [entropy_congr_support hμ.1 (g := fun _ => (0 : ℤ)) hJ, entropy_const hμ]
    have : 0 ≤ log (1 + v) := Real.log_nonneg (by linarith)
    linarith
  · set r := v / (1 + v) with hr
    have hr0 : 0 < r := div_pos h0 (by linarith)
    have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
    set q : ℤ → ℝ := fun n => (1 / 2) * (1 / (1 + v)) * r ^ n.natAbs with hq
    have hqpos : ∀ n, 0 < q n := fun n => by positivity
    have hgibbs := sum_mul_log_div_nonneg hμ (fun ω => law μ J (J ω)) (fun ω => q (J ω))
      (fun ω h => law_pos hμ.1 J h) (fun ω _ => hqpos _) (by
        rw [sum_mul_div_law hμ.1 J q]
        calc ∑ n ∈ supportImage μ J, q n
            = (1 / 2) * (1 / (1 + v)) * ∑ n ∈ supportImage μ J, r ^ n.natAbs := by
              rw [mul_sum]
          _ ≤ (1 / 2) * (1 / (1 + v)) * ((1 + r) / (1 - r)) :=
              mul_le_mul_of_nonneg_left (sum_pow_natAbs_le hr0.le hr1 _) (by positivity)
          _ ≤ 1 := by
              have h1v : 0 < 1 + v := by linarith
              have e1 : (1 + r) / (1 - r) = 1 + 2 * v := by
                rw [hr, div_eq_iff (by rw [sub_ne_zero]; exact hr1.ne')]
                field_simp
                ring
              rw [e1]
              have e2 : 1 / 2 * (1 / (1 + v)) * (1 + 2 * v) = (1 + 2 * v) / (2 * (1 + v)) := by
                field_simp
              rw [e2, div_le_one (by positivity)]
              linarith)
    have hsplit : ∑ ω, μ ω * log (law μ J (J ω) / q (J ω)) =
        -entropy μ J - ∑ ω, μ ω * log (q (J ω)) := by
      rw [entropy_eq hμ.1, ← sum_neg_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rcases (hμ.1 ω).eq_or_lt with h | h
      · rw [← h]
        ring
      · rw [Real.log_div (law_pos hμ.1 J h).ne' (hqpos _).ne']
        ring
    have hlogq : ∀ n : ℤ, log (q n) = -log 2 - log (1 + v) + (n.natAbs : ℝ) * log r := by
      intro n
      rw [hq]
      simp only
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, one_div, Real.log_inv, one_div, Real.log_inv]
      ring
    have hcross : -∑ ω, μ ω * log (q (J ω)) = log 2 + log (1 + v) + v * log (1 / r) := by
      simp only [hlogq]
      have e : ∀ ω, μ ω * (-log 2 - log (1 + v) + ((J ω).natAbs : ℝ) * log r) =
          μ ω * (-log 2 - log (1 + v)) + μ ω * |(J ω : ℝ)| * log r := by
        intro ω
        rw [Nat.cast_natAbs, Int.cast_abs]
        ring
      rw [sum_congr rfl fun ω _ => e ω, sum_add_distrib, ← sum_mul, ← sum_mul, hμ.2, ← hv,
        one_div, Real.log_inv]
      ring
    have hvr : v * log (1 / r) ≤ 1 := by
      rw [hr, one_div, inv_div]
      have := Real.log_le_sub_one_of_pos (show 0 < (1 + v) / v by positivity)
      rw [show (1 + v) / v - 1 = 1 / v by field_simp; ring] at this
      have := mul_le_mul_of_nonneg_left this h0.le
      rw [mul_one_div_cancel h0.ne'] at this
      exact this
    linarith

end B0184

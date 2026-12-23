module

public import B0076.Polynomial.LogDeriv

@[expose] public section

namespace B0076

open Polynomial

theorem eval_sub_derivative_of_roots_lt {q : ℂ[X]} (hq : q ≠ 0)
    (hroots : ∀ w, q.IsRoot w → w.im = 0) {s : ℝ} (hs : ∀ w, q.IsRoot w → w.re < s) :
    (q - derivative q).eval (s : ℂ) =
      q.eval (s : ℂ) * ((1 - (q.roots.map fun r => 1 / (s - r.re)).sum : ℝ) : ℂ) := by
  have hqs : q.eval (s : ℂ) ≠ 0 := fun h => lt_irrefl s (by simpa using hs _ h)
  rw [eval_sub, (IsAlgClosed.splits q).eval_derivative_eq_eval_mul_sum hqs, Complex.ofReal_sub,
    Complex.ofReal_one, mul_sub, mul_one]
  congr 2
  rw [show (((q.roots.map fun r => 1 / (s - r.re)).sum : ℝ) : ℂ) =
    Complex.ofRealHom (q.roots.map fun r => 1 / (s - r.re)).sum from rfl, map_multiset_sum,
    Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun r hr => ?_)
  have him := hroots r ((mem_roots hq).mp hr)
  have e : (s : ℂ) - r = ((s - r.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [Function.comp_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_div, Complex.ofReal_one, e]

theorem re_lt_neg_one_of_sub_derivative_pos {q : ℂ[X]} (hq : q ≠ 0) (hr : IsRealPolynomial q)
    (hroots : ∀ w, q.IsRoot w → w.im = 0)
    (hpos : ∀ s : ℝ, 0 ≤ s → 0 < ((q - derivative q).eval (s : ℂ)).re) :
    ∀ w, q.IsRoot w → w.re < -1 := by
  have key : ∀ s : ℝ, (∀ w, q.IsRoot w → w.re < s) → ∃ P : ℝ, 0 < P ∧
      ((q - derivative q).eval (s : ℂ)).re =
        q.leadingCoeff.re * P * (1 - (q.roots.map fun r => 1 / (s - r.re)).sum) := by
    intro s hs
    obtain ⟨P, hP, he⟩ := eval_ofReal_eq_of_roots_lt hq hr hroots hs
    refine ⟨P, hP, ?_⟩
    rw [eval_sub_derivative_of_roots_lt hq hroots hs, he, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hsum_pos : ∀ s : ℝ, (∀ w, q.IsRoot w → w.re < s) → ∀ x ∈ q.roots.map
      (fun r => 1 / (s - r.re)), 0 ≤ x := by
    intro s hs x hx
    obtain ⟨r, hr', rfl⟩ := Multiset.mem_map.mp hx
    exact (one_div_pos.mpr (sub_pos.mpr (hs r ((mem_roots hq).mp hr')))).le
  have hB : ∀ w, q.IsRoot w → w.re ≤ (q.roots.map fun r => |r.re|).sum := by
    intro w hw
    refine (le_abs_self _).trans (Multiset.single_le_sum (fun x hx => ?_) _
      (Multiset.mem_map_of_mem _ ((mem_roots hq).mpr hw)))
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  have hB0 : 0 ≤ (q.roots.map fun r => |r.re|).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  have hlc : 0 < q.leadingCoeff.re := by
    have hne : q.leadingCoeff.re ≠ 0 := fun h => leadingCoeff_ne_zero.mpr hq
      (by rw [hr.leadingCoeff_eq, h, Complex.ofReal_zero])
    by_contra hle
    have hneg : q.leadingCoeff.re < 0 := lt_of_le_of_ne (not_lt.mp hle) hne
    have hn : (0 : ℝ) ≤ (Multiset.card q.roots : ℝ) := Nat.cast_nonneg _
    have hs : ∀ w, q.IsRoot w →
        w.re < (q.roots.map fun r => |r.re|).sum + Multiset.card q.roots + 1 :=
      fun w hw => by linarith [hB w hw]
    obtain ⟨P, hP, he⟩ := key _ hs
    have hsum : (q.roots.map fun r =>
        1 / ((q.roots.map fun r => |r.re|).sum + Multiset.card q.roots + 1 - r.re)).sum ≤
        (Multiset.card q.roots : ℝ) / (Multiset.card q.roots + 1) := by
      calc _ ≤ (q.roots.map fun _ => 1 / ((Multiset.card q.roots : ℝ) + 1)).sum :=
            Multiset.sum_map_le_sum_map _ _ fun r hr' =>
              one_div_le_one_div_of_le (by positivity)
                (by linarith [hB r ((mem_roots hq).mp hr')])
        _ = (Multiset.card q.roots : ℝ) / (Multiset.card q.roots + 1) := by
          rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
          ring
    have hlt : (Multiset.card q.roots : ℝ) / (Multiset.card q.roots + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h0 := hpos ((q.roots.map fun r => |r.re|).sum + Multiset.card q.roots + 1)
      (by positivity)
    rw [he] at h0
    have := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hP)
      (show 0 < 1 - (q.roots.map fun r =>
        1 / ((q.roots.map fun r => |r.re|).sum + Multiset.card q.roots + 1 - r.re)).sum by
        linarith)
    linarith
  intro w hw
  have hmem : w ∈ q.roots := (mem_roots hq).mpr hw
  have hne : (q.roots.map Complex.re).toFinset.Nonempty :=
    ⟨w.re, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hmem)⟩
  have hM : ∀ r ∈ q.roots, r.re ≤ (q.roots.map Complex.re).toFinset.max' hne := fun r hr' =>
    Finset.le_max' _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ hr'))
  obtain ⟨r₁, hr₁, hr₁M⟩ : ∃ r₁ ∈ q.roots, r₁.re = (q.roots.map Complex.re).toFinset.max' hne :=
    Multiset.mem_map.mp (Multiset.mem_toFinset.mp (Finset.max'_mem _ hne))
  have hMneg : (q.roots.map Complex.re).toFinset.max' hne < 0 := by
    by_contra hM0
    have hs : ∀ w, q.IsRoot w → w.re < (q.roots.map Complex.re).toFinset.max' hne + 1 / 2 :=
      fun w hw => by linarith [hM w ((mem_roots hq).mpr hw)]
    obtain ⟨P, hP, he⟩ := key _ hs
    have h2 : 2 ≤ (q.roots.map fun r =>
        1 / ((q.roots.map Complex.re).toFinset.max' hne + 1 / 2 - r.re)).sum := by
      calc (2 : ℝ) = 1 / ((q.roots.map Complex.re).toFinset.max' hne + 1 / 2 - r₁.re) := by
            rw [hr₁M]
            norm_num
        _ ≤ _ := Multiset.single_le_sum (hsum_pos _ hs) _ (Multiset.mem_map_of_mem _ hr₁)
    have h0 := hpos ((q.roots.map Complex.re).toFinset.max' hne + 1 / 2) (by linarith)
    rw [he] at h0
    have := mul_neg_of_pos_of_neg (mul_pos hlc hP) (show 0 > 1 - (q.roots.map fun r =>
      1 / ((q.roots.map Complex.re).toFinset.max' hne + 1 / 2 - r.re)).sum by linarith)
    linarith
  have hs0 : ∀ w, q.IsRoot w → w.re < 0 := fun w hw => by linarith [hM w ((mem_roots hq).mpr hw)]
  obtain ⟨P, hP, he⟩ := key 0 hs0
  have h0 := hpos 0 le_rfl
  rw [he] at h0
  have h1 : 0 < 1 - (q.roots.map fun r => 1 / (0 - r.re)).sum := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (mul_pos hlc hP).le (not_lt.mp hc)
    linarith
  have h2 : 1 / (0 - w.re) ≤ (q.roots.map fun r => 1 / (0 - r.re)).sum :=
    Multiset.single_le_sum (hsum_pos 0 hs0) _ (Multiset.mem_map_of_mem _ hmem)
  have hw0 : 0 < 0 - w.re := by linarith [hs0 w hw]
  have h3 : 1 / (0 - w.re) < 1 := by linarith
  rw [div_lt_one hw0] at h3
  linarith

end B0076

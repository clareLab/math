module

public import B0162.LinearCoverBound
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace B0162

open Finset Matrix

variable {m n : ℕ}

theorem zmod_two_add_eq_zero_iff {a b : ZMod 2} : a + b = 0 ↔ a = b := by
  revert a b; decide

def systemPolynomial (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2)
    (i : Fin m) (x : Fin n → ZMod 2) : ZMod 2 :=
  (M *ᵥ x) i + f i x

theorem systemPolynomial_mem {d : ℕ} (hd : 1 ≤ d) (M : Matrix (Fin m) (Fin n) (ZMod 2))
    {f : Fin m → (Fin n → ZMod 2) → ZMod 2} (hf : ∀ i, f i ∈ reedMuller (Fin n) d) (i : Fin m) :
    systemPolynomial M f i ∈ reedMuller (Fin n) d := by
  have : systemPolynomial M f i = ⇑((LinearMap.proj i).comp M.mulVecLin) + f i := by
    funext x
    simp [systemPolynomial]
  rw [this]
  exact add_mem (reedMuller_mono hd (linear_mem _)) (hf i)

theorem mem_solutions_iff (M : Matrix (Fin m) (Fin n) (ZMod 2))
    (f : Fin m → (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    x ∈ solutions M f ↔ ∀ i, systemPolynomial M f i x = 0 := by
  simp only [solutions, mem_filter, mem_univ, true_and, systemPolynomial,
    zmod_two_add_eq_zero_iff, funext_iff]

theorem systemPolynomial_single_add {A : PartialMatrix (ZMod 2) (Fin m) (Fin n)}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {f : Fin m → (Fin n → ZMod 2) → ZMod 2}
    (hf : Consistent A f) {i : Fin m} {j : Fin n} {a : ZMod 2} (hij : A i j = some a)
    (y : Fin n → ZMod 2) :
    systemPolynomial M f i (Pi.single j 1 + y) = M i j + systemPolynomial M f i y := by
  have hfi : f i (Pi.single j 1 + y) = f i y := by
    refine hf i _ _ fun j' hj' => ?_
    have : j' ≠ j := by
      rintro rfl
      rw [hij] at hj'
      exact Option.some_ne_none _ hj'
    simp [this]
  have hcol : (M *ᵥ Pi.single j 1) i = M i j := by
    simp [mulVec, dotProduct, Pi.single_apply]
  simp only [systemPolynomial, hfi, mulVec_add, Pi.add_apply, hcol]
  ring

theorem minRank_le_of_cover {k d : ℕ} {A : PartialMatrix (ZMod 2) (Fin m) (Fin n)}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {f : Fin m → (Fin n → ZMod 2) → ZMod 2}
    (hM : IsCompletion A M) (hf : Consistent A f) (hd : 1 ≤ d)
    (hfd : ∀ i, f i ∈ reedMuller (Fin n) d) (B : (Fin k → ZMod 2) →ₗ[ZMod 2] Fin n → ZMod 2)
    (hB : ∀ x, ∃ c ∈ solutions M f, x - c ∈ LinearMap.range B) :
    minRank A ≤ reedMullerDim k d := by
  classical
  have hz : ∀ j : Fin n, ∃ z, Pi.single j 1 + B z ∈ solutions M f := by
    intro j
    obtain ⟨c, hc, hw⟩ := hB (Pi.single j 1)
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hw
    refine ⟨-w, ?_⟩
    rw [map_neg, hw]
    convert hc using 1
    abel
  choose z hz using hz
  let M' : Matrix (Fin m) (Fin n) (ZMod 2) := fun i j => systemPolynomial M f i (B (z j))
  have hM' : IsCompletion A M' := by
    intro i j a hij
    have h1 := (mem_solutions_iff M f _).1 (hz j) i
    rw [systemPolynomial_single_add hf hij] at h1
    rw [← hM i j a hij]
    exact (zmod_two_add_eq_zero_iff.1 h1).symm
  have hrank : M'.rank ≤ reedMullerDim k d := by
    rw [rank_eq_finrank_span_row]
    let ev : ((Fin k → ZMod 2) → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
      LinearMap.pi fun j => LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin k → ZMod 2 => ZMod 2)
        (z j)
    have hle : Submodule.span (ZMod 2) (Set.range M') ≤ (reedMuller (Fin k) d).map ev := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨fun w => systemPolynomial M f i (B w), ?_, rfl⟩
      simpa using affine_comp_mem B 0 (systemPolynomial_mem hd M hfd i)
    refine (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le ev _).trans ?_)
    simpa using finrank_reedMuller_le (J := Fin k) d
  exact (minRank_le hM').trans hrank

theorem minRank_eq_zero_of_forall {A : PartialMatrix (ZMod 2) (Fin m) (Fin n)}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {f : Fin m → (Fin n → ZMod 2) → ZMod 2}
    (hM : IsCompletion A M) (hf : Consistent A f) (h : ∀ i x, systemPolynomial M f i x = 0) :
    minRank A = 0 := by
  have hc : IsCompletion A 0 := by
    intro i j a hij
    have := systemPolynomial_single_add (M := M) hf hij 0
    rw [add_zero, h, h, add_zero] at this
    rw [← hM i j a hij, ← this]
    rfl
  have := minRank_le hc
  rw [rank_zero] at this
  omega

theorem card_solutions_mul_le {d : ℕ} {A : PartialMatrix (ZMod 2) (Fin m) (Fin n)}
    {M : Matrix (Fin m) (Fin n) (ZMod 2)} {f : Fin m → (Fin n → ZMod 2) → ZMod 2}
    (hM : IsCompletion A M) (hf : Consistent A f) (hd : 1 ≤ d)
    (hfd : ∀ i, f i ∈ reedMuller (Fin n) d) (hr : 1 ≤ minRank A) :
    2 ^ d * (solutions M f).card ≤ (2 ^ d - 1) * 2 ^ n := by
  classical
  have : ∃ i, systemPolynomial M f i ≠ 0 := by
    by_contra hne
    push Not at hne
    have := minRank_eq_zero_of_forall hM hf fun i x => congrFun (hne i) x
    omega
  obtain ⟨i, hi⟩ := this
  have h1 := two_pow_le_mul_card (systemPolynomial_mem hd M hfd i) hi
  have h2 : (solutions M f).card + (univ.filter fun x => systemPolynomial M f i x = 1).card ≤
      2 ^ n := by
    rw [← card_union_of_disjoint, ← card_univ_fun]
    · exact card_le_card (subset_univ _)
    · refine disjoint_left.2 fun x hx hx' => ?_
      have := (mem_solutions_iff M f x).1 hx i
      rw [(mem_filter.1 hx').2] at this
      exact one_ne_zero this
  have h3 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  zify [h3] at h1 h2 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℤ) ≤ 2 ^ d)]

theorem one_sub_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ (2 : ℝ) ^ (-x) := by
  rw [Real.rpow_def_of_pos two_pos]
  have := Real.add_one_le_exp (Real.log 2 * -x)
  have h1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) hx]

theorem degree_bound :
    ∀ (d m n : ℕ) (A : PartialMatrix (ZMod 2) (Fin m) (Fin n))
      (M : Matrix (Fin m) (Fin n) (ZMod 2)) (f : Fin m → (Fin n → ZMod 2) → ZMod 2),
      1 ≤ d → IsCompletion A M → Consistent A f → (∀ i, HasDegreeAtMost d (f i)) →
      (0 < (solutions M f).card →
        let s : ℝ := n - Real.logb 2 (solutions M f).card
        (∀ t : ℕ, Real.log 2 * d * (reedMullerDim t d : ℝ) ^ 2 < (2 : ℝ) ^ ((t : ℝ) - s) →
          minRank A ≤ reedMullerDim t d) ∧
        (minRank A : ℝ) ≤ (34 * Real.exp 1 * (2 + s / d)) ^ d) ∧
      ((solutions M f).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) - 2 ^ (-(d : ℝ)) / 370 * (minRank A : ℝ) ^ ((1 : ℝ) / d)) := by
  intro d m n A M f hd hM hf hfdeg
  have hfd : ∀ i, f i ∈ reedMuller (Fin n) d := fun i => hasDegreeAtMost_iff.1 (hfdeg i)
  set C := solutions M f with hCdef
  have hP := systemPolynomial_mem hd M hfd
  have hPC := mem_solutions_iff M f
  have hfirst : 0 < C.card → ∀ t : ℕ, Real.log 2 * d * (reedMullerDim t d : ℝ) ^ 2 <
      (2 : ℝ) ^ ((t : ℝ) - (n - Real.logb 2 C.card)) → minRank A ≤ reedMullerDim t d := by
    intro hpos t ht
    have h0 : (0 : ℝ) < C.card := by exact_mod_cast hpos
    rw [two_rpow_sub_logb h0] at ht
    obtain ⟨U, hU, hcov⟩ := exists_cover_of_lt (systemPolynomial M f) hP C hPC t ht
    obtain ⟨B, hB⟩ := exists_linearMap_range_eq U
    refine (minRank_le_of_cover hM hf hd hfd B (by rw [hB]; exact hcov)).trans
      (reedMullerDim_mono d hU)
  have hsecond : 0 < C.card →
      (minRank A : ℝ) ≤ (34 * Real.exp 1 * (2 + (n - Real.logb 2 C.card) / d)) ^ d ∧
        (34 * Real.exp 1 * (2 + (n - Real.logb 2 C.card) / d)) ^ d ≤
          (68 * Real.exp 1) ^ d * (1 + (n - Real.logb 2 C.card)) ^ d := by
    intro hpos
    have hs := sub_logb_nonneg C (card_pos.1 hpos)
    have hb := reedMullerDim_ceil_bound d hd hs
    exact ⟨(Nat.cast_le.2 (hfirst hpos _ hb.2.2)).trans hb.1, hb.2.1⟩
  refine ⟨fun hpos => ⟨hfirst hpos, (hsecond hpos).1⟩, ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  rcases Nat.eq_zero_or_pos C.card with hC0 | hpos
  · rw [hC0, Nat.cast_zero]
    positivity
  rcases Nat.eq_zero_or_pos (minRank A) with hr0 | hr1
  · rw [hr0, Nat.cast_zero, Real.zero_rpow (one_div_pos.2 hd0).ne', mul_zero, sub_zero,
      Real.rpow_natCast]
    exact_mod_cast (card_le_univ C).trans_eq (by simp)
  set s : ℝ := n - Real.logb 2 C.card with hs
  have h0 : (0 : ℝ) < C.card := by exact_mod_cast hpos
  have hs0 : 0 ≤ s := sub_logb_nonneg C (card_pos.1 hpos)
  set x : ℝ := (2 : ℝ) ^ (-(d : ℝ)) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos two_pos _
  have hx2 : x * 2 ^ d = 1 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  have hxs : x ≤ s := by
    have hcard := card_solutions_mul_le hM hf hd hfd hr1
    have h1 : (2 : ℝ) ^ (-s) ≤ 1 - x := by
      have e : (2 : ℝ) ^ (-s) = C.card / 2 ^ n := by
        have := two_rpow_sub_logb (n := n) h0 0
        rw [hs]
        simpa using this
      rw [e, div_le_iff₀ (by positivity)]
      have h3 : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
      have hc : (2 : ℝ) ^ d * C.card ≤ ((2 ^ d - 1 : ℕ) : ℝ) * 2 ^ n := by exact_mod_cast hcard
      push_cast [Nat.cast_sub h3] at hc
      calc (C.card : ℝ) = (x * 2 ^ d) * C.card := by rw [hx2, one_mul]
        _ = x * (2 ^ d * C.card) := by ring
        _ ≤ x * ((2 ^ d - 1) * 2 ^ n) := mul_le_mul_of_nonneg_left hc hx0.le
        _ = (x * 2 ^ d - x) * 2 ^ n := by ring
        _ = (1 - x) * 2 ^ n := by rw [hx2]
    have h2 := (h1.trans (one_sub_le_two_rpow_neg hx0.le))
    have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h2
    linarith
  have hmr := (hsecond hpos).1.trans (hsecond hpos).2
  have hsx : 1 + s ≤ 2 ^ (d + 1) * s := by
    have : 1 ≤ 2 ^ d * s := by
      calc (1 : ℝ) = x * 2 ^ d := hx2.symm
        _ ≤ s * 2 ^ d := by gcongr
        _ = 2 ^ d * s := mul_comm _ _
    have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right h2d hs0]
  have hroot : (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤ 68 * Real.exp 1 * 2 ^ (d + 1) * s := by
    have hle : (minRank A : ℝ) ≤ (68 * Real.exp 1 * 2 ^ (d + 1) * s) ^ d := by
      refine hmr.trans ?_
      rw [← mul_pow, mul_assoc (68 * Real.exp 1)]
      exact pow_le_pow_left₀ (by positivity) (by gcongr) d
    calc (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤
          ((68 * Real.exp 1 * 2 ^ (d + 1) * s) ^ d) ^ ((1 : ℝ) / d) :=
          Real.rpow_le_rpow (by positivity) hle (by positivity)
      _ = 68 * Real.exp 1 * 2 ^ (d + 1) * s := by
          rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
  have hcmp : x / 370 * (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤ s := by
    have he := Real.exp_one_lt_d9
    calc x / 370 * (minRank A : ℝ) ^ ((1 : ℝ) / d) ≤
          x / 370 * (68 * Real.exp 1 * 2 ^ (d + 1) * s) := by gcongr
      _ = (x * 2 ^ d) * (136 * Real.exp 1 / 370) * s := by ring
      _ ≤ s := by
          rw [hx2, one_mul]
          have : 136 * Real.exp 1 / 370 ≤ 1 := by
            rw [div_le_one (by norm_num)]
            linarith
          nlinarith
  have hcard : (C.card : ℝ) = (2 : ℝ) ^ ((n : ℝ) - s) := by
    rw [hs, sub_sub_cancel, Real.rpow_logb (by norm_num) (by norm_num) h0]
  rw [hcard]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end B0162

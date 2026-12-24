module

public import B0088.Convex.Counting
public import B0088.Entropy.Bias
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

namespace B0088

open MeasureTheory Finset
open scoped ENNReal

variable {m : ℕ}

noncomputable def signVector (σ : Fin m → Bool) : Fin m → ℝ := fun i => rademacher (σ i)

open Classical in
theorem exists_point_of_many_translates {K : Set (Fin m → ℝ)} (hKm : MeasurableSet K)
    (hK1 : ∀ x ∈ K, ∀ i, |x i| ≤ 1) {r H : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ H)
    (hvol : ENNReal.ofReal (H * (2 + 2 * r) ^ m) < 2 ^ m * volume K) :
    ∃ p : Fin m → ℝ, H < ((univ : Finset (Fin m → Bool)).filter
      fun σ => p - r • signVector σ ∈ K).card := by
  by_contra hne
  push Not at hne
  set T : (Fin m → Bool) → Set (Fin m → ℝ) := fun σ => (fun p => p + -(r • signVector σ)) ⁻¹' K
    with hT
  set B : Set (Fin m → ℝ) := Set.Icc (fun _ => -(1 + r)) (fun _ => 1 + r) with hB
  have hTm : ∀ σ, MeasurableSet (T σ) := fun σ =>
    hKm.preimage (measurable_id.add_const _)
  have hTB : ∀ σ, T σ ⊆ B := by
    intro σ p hp
    have h := hK1 _ hp
    refine ⟨fun i => ?_, fun i => ?_⟩ <;>
    · have hi := h i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, signVector] at hi
      have hs := abs_rademacher (σ i)
      have h1 := abs_le.mp hi
      have h2 := abs_le.mp hs.le
      have h3 : |r * rademacher (σ i)| ≤ r := by rw [abs_mul, hs, abs_of_nonneg hr, mul_one]
      have h4 := abs_le.mp h3
      dsimp only
      linarith [h1.1, h1.2, h4.1, h4.2]
  have hvolT : ∀ σ, volume (T σ) = volume K := fun σ =>
    measure_preimage_add_right volume _ K
  have hsum : ∑ σ, volume (T σ) = 2 ^ m * volume K := by
    rw [sum_congr rfl fun σ _ => hvolT σ, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hint : ∑ σ, volume (T σ) = ∫⁻ p in B, ∑ σ, (T σ).indicator 1 p := by
    rw [lintegral_finsetSum _ fun σ _ => (measurable_one.indicator (hTm σ))]
    refine sum_congr rfl fun σ _ => ?_
    rw [lintegral_indicator (hTm σ), Measure.restrict_restrict (hTm σ),
      Set.inter_eq_left.mpr (hTB σ)]
    simp
  have hle : ∫⁻ p in B, ∑ σ, (T σ).indicator 1 p ≤ ∫⁻ _ in B, ENNReal.ofReal H := by
    refine setLIntegral_mono measurable_const fun p _ => ?_
    have e : ∑ σ, (T σ).indicator (1 : (Fin m → ℝ) → ℝ≥0∞) p =
        (((univ : Finset (Fin m → Bool)).filter fun σ =>
          p - r • signVector σ ∈ K).card : ℝ≥0∞) := by
      rw [card_filter]
      push_cast
      refine sum_congr rfl fun σ _ => ?_
      simp only [hT, Set.indicator_apply, Set.mem_preimage, Pi.one_apply, ← sub_eq_add_neg]
    rw [e]
    have := hne p
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal this
  have hBvol : volume B = ENNReal.ofReal ((2 + 2 * r) ^ m) := by
    rw [hB, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by linarith)]
    congr 1
    rw [prod_const, card_univ, Fintype.card_fin]
    ring_nf
  rw [setLIntegral_const, hBvol, ← ENNReal.ofReal_mul hH] at hle
  rw [← hsum, hint] at hvol
  exact absurd (hvol.trans_le hle) (lt_irrefl _)

theorem rademacher_sub_cases (b c : Bool) :
    ((rademacher b - rademacher c) / 2 = -1 ↔ b = false ∧ c = true) ∧
      ((rademacher b - rademacher c) / 2 = 1 ↔ b = true ∧ c = false) ∧
      ((rademacher b - rademacher c) / 2 = 0 ↔ b = c) := by
  cases b <;> cases c <;> norm_num

open Classical in
theorem exists_partialColoring (hm : 2 ≤ m) {K : Set (Fin m → ℝ)} (hKc : IsClosed K)
    (hKconv : Convex ℝ K) (hKsymm : ∀ x ∈ K, -x ∈ K) (hK1 : ∀ x ∈ K, ∀ i, |x i| ≤ 1)
    {ϑ : ℝ} (hϑ : 9 / 10 ≤ ϑ) (hvol : ENNReal.ofReal ((2 * ϑ) ^ m / 2) ≤ volume K) :
    ∃ x : Fin m → ℝ, (∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) ∧ (fun i => x i / 64) ∈ K ∧
      (m : ℝ) / 128 ≤ ((univ : Finset (Fin m)).filter fun i => x i = -1).card := by
  set K' := m / 64 with hK'
  set Hb : ℝ := 64 ^ K' * (65 / 64) ^ m
  have hball : ∀ σ₀ : Fin m → Bool, (((univ : Finset (Fin m → Bool)).filter fun σ =>
      (univ.filter fun i => σ i ≠ σ₀ i).card ≤ K').card : ℝ) ≤ Hb := by
    intro σ₀
    have h := card_hamming_le σ₀ K' (θ := 1 / 64) (by norm_num) (by norm_num)
    have e1 : ((1 : ℝ) / 64)⁻¹ = 64 := by norm_num
    have e2 : (1 : ℝ) + 1 / 64 = 65 / 64 := by norm_num
    rw [e1, e2] at h
    exact h
  have hHb : Hb ≤ (107 / 100) ^ m * (65 / 64) ^ m :=
    mul_le_mul_of_nonneg_right (pow_le_of_pow_ge (by norm_num) (by norm_num)
      (by norm_num) (Nat.mul_div_le m 64)) (by positivity)
  have hHb0 : 0 ≤ Hb := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 107 / 100 * (65 / 64) * (65 / 32) := ⟨_, rfl⟩
  have hnum : (107 / 100 : ℝ) ^ m * (65 / 64) ^ m * (2 + 2 * (1 / 64)) ^ m <
      2 ^ m * ((2 * ϑ) ^ m / 2) := by
    have e1 : (107 / 100 : ℝ) ^ m * (65 / 64) ^ m * (2 + 2 * (1 / 64)) ^ m = a ^ m := by
      rw [ha, mul_pow, mul_pow]
      norm_num
    have e2 : (2 : ℝ) ^ m * ((2 * ϑ) ^ m / 2) = (4 * ϑ) ^ m / 2 := by
      rw [show (4 : ℝ) * ϑ = 2 * (2 * ϑ) by ring, mul_pow 2 (2 * ϑ) m]
      ring
    rw [e1, e2]
    have h1 : 8 / 5 * a ≤ 4 * ϑ := by rw [ha]; linarith
    have h2 : (8 / 5 * a) ^ m ≤ (4 * ϑ) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    have h3 : ((8 : ℝ) / 5) ^ 2 ≤ (8 / 5) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have h4 : 0 < a ^ m := by positivity
    rw [mul_pow] at h2
    have h5 := mul_le_mul_of_nonneg_right h3 h4.le
    have h6 : ((8 : ℝ) / 5) ^ 2 = 64 / 25 := by norm_num
    rw [h6] at h5
    have h7 := h5.trans h2
    linarith [h7, h4]
  have hcond : ENNReal.ofReal (Hb * (2 + 2 * (1 / 64)) ^ m) < 2 ^ m * volume K := by
    calc ENNReal.ofReal (Hb * (2 + 2 * (1 / 64)) ^ m)
        ≤ ENNReal.ofReal ((107 / 100) ^ m * (65 / 64) ^ m * (2 + 2 * (1 / 64)) ^ m) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hHb (by positivity))
      _ < ENNReal.ofReal (2 ^ m * ((2 * ϑ) ^ m / 2)) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hnum
      _ = 2 ^ m * ENNReal.ofReal ((2 * ϑ) ^ m / 2) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          norm_num
      _ ≤ 2 ^ m * volume K := by gcongr
  obtain ⟨p, hp⟩ := exists_point_of_many_translates hKc.measurableSet hK1 (by norm_num) hHb0
    hcond
  set F := (univ : Finset (Fin m → Bool)).filter fun σ => p - (1 / 64 : ℝ) • signVector σ ∈ K
  have hFne : F.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < F.card := lt_of_le_of_lt hHb0 hp
    exact_mod_cast this
  obtain ⟨σ₀, hσ₀⟩ := hFne
  have hns : ¬ F ⊆ (univ : Finset (Fin m → Bool)).filter fun σ =>
      (univ.filter fun i => σ i ≠ σ₀ i).card ≤ K' := by
    intro hsub
    have h1 := card_le_card hsub
    have h2 : (F.card : ℝ) ≤ Hb := (Nat.cast_le.mpr h1).trans (hball σ₀)
    linarith
  obtain ⟨σ, hσF, hσnot⟩ := not_subset.mp hns
  have hd : K' < (univ.filter fun i => σ i ≠ σ₀ i).card := by
    by_contra h
    exact hσnot (mem_filter.mpr ⟨mem_univ _, not_lt.mp h⟩)
  set y : Fin m → ℝ := fun i => (rademacher (σ i) - rademacher (σ₀ i)) / 2 with hy
  have hyK : (fun i => y i / 64) ∈ K := by
    have ha' := (mem_filter.mp hσ₀).2
    have hb' := hKsymm _ (mem_filter.mp hσF).2
    have h := hKconv ha' hb' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert h using 1
    ext i
    simp only [hy, signVector, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply,
      smul_eq_mul]
    ring
  have hyv : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1 := by
    intro i
    simp only [hy]
    cases σ i <;> cases σ₀ i <;> norm_num
  have hcount : ((univ.filter fun i => y i = -1).card : ℝ) +
      (univ.filter fun i => y i = 1).card = (univ.filter fun i => σ i ≠ σ₀ i).card := by
    have hunion : univ.filter (fun i => σ i ≠ σ₀ i) =
        univ.filter (fun i => y i = -1) ∪ univ.filter (fun i => y i = 1) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_union, hy, (rademacher_sub_cases _ _).1,
        (rademacher_sub_cases _ _).2.1]
      cases σ i <;> cases σ₀ i <;> simp
    have hdisj : Disjoint (univ.filter fun i => y i = -1) (univ.filter fun i => y i = 1) := by
      rw [disjoint_filter]
      intro i _ h1 h2
      rw [h1] at h2
      norm_num at h2
    rw [hunion, card_union_of_disjoint hdisj]
    push_cast
    ring
  have hdm : (m : ℝ) / 64 < (univ.filter fun i => σ i ≠ σ₀ i).card := by
    have h1 : m < 64 * (K' + 1) := by
      rw [hK']
      omega
    have h2 : K' + 1 ≤ (univ.filter fun i => σ i ≠ σ₀ i).card := hd
    have h3 : (m : ℝ) < 64 * ((univ.filter fun i => σ i ≠ σ₀ i).card : ℝ) := by
      exact_mod_cast lt_of_lt_of_le h1 (Nat.mul_le_mul_left 64 h2)
    linarith
  rcases le_total ((univ.filter fun i => y i = 1).card : ℝ)
    ((univ.filter fun i => y i = -1).card) with h | h
  · refine ⟨y, hyv, hyK, ?_⟩
    linarith
  · refine ⟨fun i => -y i, fun i => ?_, ?_, ?_⟩
    · rcases hyv i with h1 | h1 | h1 <;> simp [h1]
    · have := hKsymm _ hyK
      convert this using 1
      ext i
      simp only [Pi.neg_apply]
      ring
    · have e : (univ.filter fun i => -y i = -1) = univ.filter fun i => y i = 1 := by
        ext i
        simp only [mem_filter, mem_univ, true_and, neg_inj]
      rw [e]
      linarith

end B0088

module

public import B0122.Lattice.Perturbation
public import B0122.Lattice.BoxFamily
public import B0122.Analysis.ExponentialBounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import B0122.Entropy.A1Defect

@[expose] public section

namespace B0122

open B0077 hiding ampliation Configuration
open Matrix

variable {k : ℕ}

theorem card_box (L : ℕ) : ((box L).card : ℝ) = 10000 * (L : ℝ) ^ 2 := by
  have h : (100 * (L : ℤ)) = ((100 * L : ℕ) : ℤ) := by push_cast; ring
  rw [box, Finset.card_product, Int.card_Ico, sub_zero, h, Int.toNat_natCast]
  push_cast
  ring

theorem negMulLog_le_two_sqrt {s : ℝ} (hs : 0 ≤ s) : Real.negMulLog s ≤ 2 * Real.sqrt s := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  have hq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have h1 : Real.log (Real.sqrt s)⁻¹ ≤ (Real.sqrt s)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv, Real.log_sqrt hs.le] at h1
  have h4 : s * (-(Real.log s / 2)) ≤ s * ((Real.sqrt s)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left h1 hs.le
  have h5 : s * (Real.sqrt s)⁻¹ = Real.sqrt s := by
    rw [← div_eq_mul_inv, Real.div_sqrt]
  unfold Real.negMulLog
  nlinarith

theorem entropyBound_le (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    entropyBound k n s ≤ ((k : ℝ) * n + 5) * Real.sqrt s := by
  unfold entropyBound
  have hl : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hq := Real.sqrt_nonneg s
  have h1 : s ≤ Real.sqrt s := by
    have h := Real.sqrt_le_sqrt hs1
    rw [Real.sqrt_one] at h
    nlinarith [Real.mul_self_sqrt hs0]
  have h2 := negMulLog_le_two_sqrt hs0
  have hkn : 0 ≤ (k : ℝ) * n * Real.log 2 := by positivity
  have h3 : 3 * Real.sqrt s ≤ 5 * Real.sqrt s * Real.log 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl.le hq]
  have h4 := mul_le_mul_of_nonneg_left h1 hkn
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem sqrt_le_of_sq_le_pow {s L ρ : ℝ} (hs : 0 ≤ s) (hL : 1 ≤ L) (hρ : 0 ≤ ρ)
    (h : s ^ 2 ≤ 16 * L * ρ ^ 4) : Real.sqrt s ≤ 2 * L * ρ := by
  have hX : 0 ≤ 2 * L * ρ := by positivity
  have h1 : s ^ 2 ≤ ((2 * L * ρ) ^ 2) ^ 2 := by
    have : 16 * L * ρ ^ 4 ≤ ((2 * L * ρ) ^ 2) ^ 2 := by
      have hL3 : L ≤ L ^ 4 := le_self_pow₀ hL (by norm_num)
      have hρ4 : 0 ≤ ρ ^ 4 := by positivity
      nlinarith
    linarith
  have h2 : s ≤ (2 * L * ρ) ^ 2 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hs, Real.sqrt_sq (by positivity)] at this
  have := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq hX] at this

theorem exists_defect_perturbation (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ L : ℕ,
      ∀ ψ φ : Configuration k (box L) → ℂ, star ψ ⬝ᵥ ψ = 1 → star φ ⬝ᵥ φ = 1 →
      ∀ t : ℝ, 0 ≤ t → ∑ c, ‖ψ c - φ c‖ ^ 2 ≤ t ^ 2 → t ^ 2 ≤ 4 * L * r ^ L →
        2 * t ≤ Real.exp (-1) →
      ∀ B C D : Finset Site, C ⊆ box L → Disjoint B C → Disjoint B D → Disjoint C D →
        ∀ ℓ : ℝ, (∀ x ∈ C, ∀ y ∈ box L \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) →
          a1Defect φ B C D ≤ a1Defect ψ B C D + C₁ * Real.exp (-c₀ * ℓ) := by
  set ρ := Real.sqrt (Real.sqrt r) with hρdef
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hsr
  have hsr1 : Real.sqrt r < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hr0.le hr1
  have hρ1 : ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hsr.le hsr1
  have hρ4 : ρ ^ 4 = r := by
    rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρdef, Real.sq_sqrt hsr.le, Real.sq_sqrt hr0.le]
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_pow_mul_pow_le_sqrt 3 hρ0.le hρ1
  have hq0 : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ0
  have hq1 : Real.sqrt ρ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt hρ0.le hρ1
  have hlog : Real.log (Real.sqrt ρ) < 0 := Real.log_neg hq0 hq1
  refine ⟨-Real.log (Real.sqrt ρ) / 200, by linarith, 8 * (k * 10000 + 5) * C₀,
    by positivity, ?_⟩
  intro L ψ φ hψ hφ t ht0 hsum htL ht1 B C D hC hBC hBD hCD ℓ hdist
  have hpos : 0 ≤ 8 * (k * 10000 + 5) * C₀ * Real.exp (-(-Real.log (Real.sqrt ρ) / 200) * ℓ) := by
    positivity
  by_cases hCe : C = ∅
  · subst hCe
    rw [a1Defect_eq_zero_of_empty]
    have := a1Defect_nonneg ψ hBC hBD hCD
    linarith
  by_cases hEe : box L \ (B ∪ C ∪ D) = ∅
  · rw [a1Defect_eq_zero_of_cover φ hBC hBD hCD hEe]
    have := a1Defect_nonneg ψ hBC hBD hCD
    linarith
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hCe
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hEe
  have hLℓ : ℓ ≤ 200 * L := by
    have h1 := hdist x hx y hy
    have h2 := one_add_latticeDist_le (hC hx) (Finset.mem_sdiff.mp hy).1
    linarith
  have hs : 2 * Real.sqrt (∑ c, ‖ψ c - φ c‖ ^ 2) ≤ 2 * t := by
    have := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_sq ht0] at this
    linarith
  have hdiff := abs_le.mp (abs_a1Defect_sub_le hψ hφ B C D hs ht1)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast one_le_of_mem_box (hC hx)
  have he1 : Real.exp (-1) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    norm_num
  have hEB := entropyBound_le (k := k) (box L).card (by linarith : 0 ≤ 2 * t) (by linarith)
  rw [card_box] at hEB
  have hsq : Real.sqrt (2 * t) ≤ 2 * L * ρ ^ L := by
    refine sqrt_le_of_sq_le_pow (by linarith) hLr (pow_nonneg hρ0.le L) ?_
    have : (ρ ^ L) ^ 4 = r ^ L := by rw [← pow_mul, mul_comm, pow_mul, hρ4]
    rw [this]
    nlinarith
  have hbound : 4 * entropyBound k (box L).card (2 * t) ≤
      8 * (k * 10000 + 5) * ((L : ℝ) ^ 3 * ρ ^ L) := by
    have hρL : 0 ≤ ρ ^ L := pow_nonneg hρ0.le L
    have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
    have hA : 0 ≤ (k : ℝ) * (10000 * (L : ℝ) ^ 2) + 5 := by positivity
    calc 4 * entropyBound k (box L).card (2 * t)
        ≤ 4 * (((k : ℝ) * (10000 * (L : ℝ) ^ 2) + 5) * Real.sqrt (2 * t)) := by linarith
      _ ≤ 4 * (((k : ℝ) * (10000 * (L : ℝ) ^ 2) + 5) * (2 * L * ρ ^ L)) := by gcongr
      _ ≤ 8 * (k * 10000 + 5) * ((L : ℝ) ^ 3 * ρ ^ L) := by
        have : ((k : ℝ) * (10000 * (L : ℝ) ^ 2) + 5) * L ≤ (k * 10000 + 5) * (L : ℝ) ^ 3 := by
          have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hL3 : (L : ℝ) ≤ (L : ℝ) ^ 3 := le_self_pow₀ hLr (by norm_num)
          nlinarith
        have h5 := mul_le_mul_of_nonneg_right this hρL
        nlinarith
  have hexp : Real.sqrt ρ ^ L ≤ Real.exp (-(-Real.log (Real.sqrt ρ) / 200) * ℓ) := by
    rw [← Real.exp_log (pow_pos hq0 L), Real.log_pow, Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hLℓ) (neg_nonneg.mpr hlog.le)]
  have hfin : 4 * entropyBound k (box L).card (2 * t) ≤
      8 * (k * 10000 + 5) * C₀ * Real.exp (-(-Real.log (Real.sqrt ρ) / 200) * ℓ) := by
    have h1 := hC₀ L
    have h8 : (0 : ℝ) ≤ 8 * (k * 10000 + 5) := by positivity
    calc 4 * entropyBound k (box L).card (2 * t) ≤ 8 * (k * 10000 + 5) * ((L : ℝ) ^ 3 * ρ ^ L) :=
          hbound
      _ ≤ 8 * (k * 10000 + 5) * (C₀ * Real.sqrt ρ ^ L) := mul_le_mul_of_nonneg_left h1 h8
      _ ≤ 8 * (k * 10000 + 5) * (C₀ * Real.exp (-(-Real.log (Real.sqrt ρ) / 200) * ℓ)) := by
          gcongr
      _ = _ := by ring
  linarith [hdiff.1]

end B0122

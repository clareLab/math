module

public import B0157.DeficitBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace B0157

open Finset Real

theorem exists_drop_le (f : ℕ → ℝ) (h : ℕ) :
    ∀ j : ℕ, ∃ i, h ≤ i ∧ i ≤ h + j ∧
      f i - f (i + 1) ≤ (f h - f (h + j + 1)) / (j + 1 : ℕ) := by
  intro j
  induction j with
  | zero => exact ⟨h, le_refl _, by omega, by simp⟩
  | succ j ih =>
    obtain ⟨i, hi1, hi2, hi3⟩ := ih
    by_cases hlast : f (h + j + 1) - f (h + j + 1 + 1) ≤
        (f h - f (h + (j + 1) + 1)) / (j + 1 + 1 : ℕ)
    · exact ⟨h + j + 1, by omega, by omega, hlast⟩
    · push Not at hlast
      refine ⟨i, hi1, by omega, hi3.trans ?_⟩
      have e : h + (j + 1) + 1 = h + j + 1 + 1 := by ring
      rw [e] at hlast ⊢
      have hj1 : (0 : ℝ) < (j + 1 : ℕ) := by positivity
      have hj2 : (0 : ℝ) < (j + 1 + 1 : ℕ) := by positivity
      rw [div_le_div_iff₀ hj1 hj2]
      rw [div_lt_iff₀ hj2] at hlast
      push_cast at hlast ⊢
      nlinarith

theorem three_rpow_le {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    1 + c * x ≤ (3 : ℝ) ^ (c * x) := by
  have hlog : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h := Real.add_one_le_exp (Real.log 3 * (c * x))
  have hcx : 0 ≤ c * x := mul_nonneg hc hx
  nlinarith

theorem pow_rpow_neg_le {D : ℕ} (i : ℕ) :
    ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ))) ≤ 1 / (1 + i / (2 * D + 2 : ℝ)) := by
  have hc : (0 : ℝ) ≤ 1 / (2 * D + 2 : ℝ) := by positivity
  rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    inv_eq_one_div]
  have h := three_rpow_le hc (Nat.cast_nonneg i)
  have e : (1 / (2 * D + 2 : ℝ)) * i = i * (1 / (2 * D + 2)) := mul_comm _ _
  rw [e] at h
  have hpos : (0 : ℝ) < 1 + i / (2 * D + 2) := by positivity
  refine one_div_le_one_div_of_le hpos ?_
  have e2 : (i : ℝ) / (2 * D + 2) = i * (1 / (2 * D + 2)) := by ring
  rw [e2]
  exact h

noncomputable def rateConstant (D : ℕ) : ℝ := 2000 * (D + 1) ^ 2 * 2 ^ D

theorem rateConstant_ge (D : ℕ) : 2000 * ((D : ℝ) + 1) ≤ rateConstant D := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have h1 : (D : ℝ) + 1 ≤ (D + 1) ^ 2 := by nlinarith
  unfold rateConstant
  have h3 : (0 : ℝ) ≤ (D + 1) ^ 2 := by positivity
  nlinarith

theorem rateConstant_pos (D : ℕ) : 0 < rateConstant D := by
  unfold rateConstant
  positivity

theorem deficitBound_le_of_drop {D : ℕ} {h L i : ℕ} (hh : 2 * D + 2 ≤ h) (hL1 : 2 * h ≤ L)
    (hL2 : L ≤ 2 * h + 1) (hi : h ≤ i) {X Δ : ℝ} (hX : X ≤ 2 * rateConstant D / Real.sqrt L)
    (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 2 * X / L) :
    deficitBound D ((3 : ℝ) ^ i) Δ ≤ rateConstant D / Real.sqrt L := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2D : (1 : ℝ) ≤ 2 ^ D := one_le_pow₀ (by norm_num)
  have hC₁pos := rateConstant_pos D
  have hC₁big : 2000 ≤ rateConstant D := by
    have := rateConstant_ge D
    linarith
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hLpos.le
  have hsLh : Real.sqrt L ≤ 2 * h := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast hL2
    nlinarith
  have hA : 4 * ((1 / 2 + D * 2 ^ D) * ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ)))) ≤
      rateConstant D / (2 * Real.sqrt L) := by
    have hp := pow_rpow_neg_le (D := D) i
    have hi' : (h : ℝ) ≤ i := by exact_mod_cast hi
    have hcD : (0 : ℝ) < 2 * D + 2 := by positivity
    have h1 : 1 / (1 + i / (2 * D + 2 : ℝ)) ≤ (2 * D + 2) / h := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have e : (2 * D + 2 : ℝ) * (1 + i / (2 * D + 2)) = 2 * D + 2 + i := by field_simp
      rw [e]
      linarith
    have haD : (1 / 2 + D * 2 ^ D : ℝ) ≤ (D + 1) * 2 ^ D := by nlinarith
    have hη0 : (0 : ℝ) ≤ ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ))) := by positivity
    have hη1 : ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ))) ≤ (2 * D + 2) / h := hp.trans h1
    have hpos : (0 : ℝ) ≤ (D + 1) ^ 2 * 2 ^ D := by positivity
    calc 4 * ((1 / 2 + D * 2 ^ D) * ((3 : ℝ) ^ i) ^ (-(1 / (2 * D + 2 : ℝ))))
        ≤ 4 * ((D + 1) * 2 ^ D * ((2 * D + 2) / h)) := by
          have := mul_le_mul haD hη1 hη0 (by positivity)
          linarith
      _ = 8 * (D + 1) ^ 2 * 2 ^ D / h := by ring
      _ ≤ rateConstant D / (2 * Real.sqrt L) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), rateConstant]
          nlinarith [mul_le_mul_of_nonneg_left hsLh hpos,
            mul_nonneg hpos (by positivity : (0 : ℝ) ≤ h)]
  have hB : 4 * (12 * Δ ^ ((1 : ℝ) / 3)) ≤ rateConstant D / (2 * Real.sqrt L) := by
    have hcube : (Δ ^ ((1 : ℝ) / 3)) ^ 3 = Δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ0]
      norm_num
    have hΔle : Δ ≤ 4 * rateConstant D / (L * Real.sqrt L) := by
      calc Δ ≤ 2 * X / L := hΔ
        _ ≤ 2 * (2 * rateConstant D / Real.sqrt L) / L := by gcongr
        _ = 4 * rateConstant D / (L * Real.sqrt L) := by ring
    have hb0 : (0 : ℝ) ≤ rateConstant D / (2 * Real.sqrt L) := by positivity
    have ha0 : (0 : ℝ) ≤ 4 * (12 * Δ ^ ((1 : ℝ) / 3)) := by positivity
    rw [← pow_le_pow_iff_left₀ ha0 hb0 (by norm_num : (3 : ℕ) ≠ 0)]
    have e1 : (4 * (12 * Δ ^ ((1 : ℝ) / 3))) ^ 3 = 48 ^ 3 * Δ := by
      calc (4 * (12 * Δ ^ ((1 : ℝ) / 3))) ^ 3 = 48 ^ 3 * (Δ ^ ((1 : ℝ) / 3)) ^ 3 := by ring
        _ = 48 ^ 3 * Δ := by rw [hcube]
    have e2 : (rateConstant D / (2 * Real.sqrt L)) ^ 3 =
        rateConstant D ^ 3 / (8 * (L * Real.sqrt L)) := by
      rw [div_pow, mul_pow, show Real.sqrt L ^ 3 = L * Real.sqrt L by rw [pow_succ, hsq]]
      norm_num
    rw [e1, e2]
    have hLs : 0 < L * Real.sqrt L := by positivity
    calc (48 : ℝ) ^ 3 * Δ ≤ 48 ^ 3 * (4 * rateConstant D / (L * Real.sqrt L)) := by gcongr
      _ ≤ rateConstant D ^ 3 / (8 * (L * Real.sqrt L)) := by
          rw [mul_div_assoc', div_le_div_iff₀ hLs (by positivity)]
          have hsqC : (48 : ℝ) ^ 3 * 32 ≤ rateConstant D ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hsqC (le_of_lt (mul_pos hC₁pos hLs))]
  unfold deficitBound
  have e : rateConstant D / Real.sqrt L =
      rateConstant D / (2 * Real.sqrt L) + rateConstant D / (2 * Real.sqrt L) := by ring
  rw [e]
  linarith

theorem small_le_rateConstant {D L : ℕ} (hL1 : 1 ≤ L) (hL : L < 4 * D + 4) {Y : ℝ}
    (hY : Y ≤ 1) : Y ≤ rateConstant D / Real.sqrt L := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsLL : Real.sqrt L ≤ L := by
    rw [Real.sqrt_le_left hLpos.le]
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    nlinarith
  have hLC : (L : ℝ) ≤ rateConstant D := by
    have : (L : ℝ) ≤ 4 * D + 4 := by exact_mod_cast hL.le
    have := rateConstant_ge D
    linarith
  rw [le_div_iff₀ hsL]
  by_cases hYn : Y ≤ 0
  · nlinarith [rateConstant_pos D]
  · push Not at hYn
    nlinarith

theorem exists_drop_deficitBound {D : ℕ} (E : ℕ → ℝ) (Lmax L : ℕ) (hLm : L ≤ Lmax)
    (h0 : ∀ i ≤ Lmax, 0 ≤ E i) (hanti : ∀ i j, i ≤ j → j ≤ Lmax → E j ≤ E i) (hL : 4 * D + 4 ≤ L)
    (hih : E (L / 2) ≤ rateConstant D / Real.sqrt (L / 2 : ℕ)) :
    ∃ i, L / 2 ≤ i ∧ i + 1 ≤ L ∧ (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i ∧
      deficitBound D ((3 : ℝ) ^ i) (E i - E (i + 1)) ≤ rateConstant D / Real.sqrt L := by
  set h := L / 2 with hh
  have hh1 : 2 * D + 2 ≤ h := by omega
  have hhL : h < L := by omega
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hLpos
  have hsh : Real.sqrt L / 2 ≤ Real.sqrt h := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_left (by positivity)]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (L : ℝ) ≤ 2 * h + 1 := by exact_mod_cast (show L ≤ 2 * h + 1 by omega)
    nlinarith
  have hXb : E h ≤ 2 * rateConstant D / Real.sqrt L := by
    refine hih.trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) hsL]
    nlinarith [rateConstant_pos D]
  obtain ⟨i, hi1, hi2, hi3⟩ := exists_drop_le E h (L - h - 1)
  have hLh : h + (L - h - 1) + 1 = L := by omega
  rw [hLh] at hi3
  have hcast : ((L - h - 1 + 1 : ℕ) : ℝ) = L - h := by
    rw [show L - h - 1 + 1 = L - h by omega, Nat.cast_sub hhL.le]
  rw [hcast] at hi3
  have hLh' : (L : ℝ) / 2 ≤ L - h := by
    have : (2 * h : ℝ) ≤ L := by exact_mod_cast (show 2 * h ≤ L by omega)
    linarith
  have hEh0 := h0 h (by omega)
  have hEL0 := h0 L hLm
  have hΔ0 : 0 ≤ E i - E (i + 1) := by
    have := hanti i (i + 1) (by omega) (by omega)
    linarith
  have hΔ : E i - E (i + 1) ≤ 2 * E h / L := by
    refine hi3.trans ?_
    have hpos : (0 : ℝ) < L - h := by linarith
    rw [div_le_div_iff₀ hpos hLpos]
    nlinarith
  refine ⟨i, hi1, by omega, ?_, deficitBound_le_of_drop hh1 (by omega) (by omega) hi1 hXb hΔ0 hΔ⟩
  calc (2 : ℝ) ^ (2 * D + 2) ≤ 3 ^ (2 * D + 2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) (by omega)

theorem recursion_bound {D : ℕ} (E : ℕ → ℝ) (Lmax : ℕ) (h0 : ∀ i ≤ Lmax, 0 ≤ E i)
    (h1 : ∀ i ≤ Lmax, E i ≤ 1) (hanti : ∀ i j, i ≤ j → j ≤ Lmax → E j ≤ E i)
    (hstep : ∀ i, i + 1 ≤ Lmax → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
      E (i + 1) ≤ deficitBound D ((3 : ℝ) ^ i) (E i - E (i + 1))) :
    ∀ L, 1 ≤ L → L ≤ Lmax → E L ≤ rateConstant D / Real.sqrt L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro hL1 hLm
  by_cases hsmall : L < 4 * D + 4
  · exact small_le_rateConstant hL1 hsmall (h1 L hLm)
  · push Not at hsmall
    have hih := ih (L / 2) (by omega) (by omega) (by omega)
    obtain ⟨i, hi1, hi2, hi3, hb⟩ := exists_drop_deficitBound E Lmax L hLm h0 hanti hsmall hih
    have hEL : E L ≤ E (i + 1) := hanti (i + 1) L hi2 hLm
    have hs := hstep i (by omega) hi3
    linarith

theorem deficit_bound {D : ℕ} (E : ℕ → ℝ) (Lmax : ℕ) (h0 : ∀ i ≤ Lmax, 0 ≤ E i)
    (h1 : ∀ i ≤ Lmax, E i ≤ 1) (hanti : ∀ i j, i ≤ j → j ≤ Lmax → E j ≤ E i)
    (hstep : ∀ i, i + 1 ≤ Lmax → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
      E (i + 1) ≤ deficitBound D ((3 : ℝ) ^ i) (E i - E (i + 1)))
    {Y : ℝ} (hY1 : Y ≤ 1)
    (hY : ∀ i, i + 1 ≤ Lmax → (2 : ℝ) ^ (2 * D + 2) ≤ (3 : ℝ) ^ i →
      Y ≤ deficitBound D ((3 : ℝ) ^ i) (E i - E (i + 1))) (hL1 : 1 ≤ Lmax) :
    Y ≤ rateConstant D / Real.sqrt Lmax := by
  by_cases hsmall : Lmax < 4 * D + 4
  · exact small_le_rateConstant hL1 hsmall hY1
  · push Not at hsmall
    have hih := recursion_bound E Lmax h0 h1 hanti hstep (Lmax / 2) (by omega) (by omega)
    obtain ⟨i, hi1, hi2, hi3, hb⟩ := exists_drop_deficitBound E Lmax Lmax le_rfl h0 hanti hsmall hih
    have hs := hY i hi2 hi3
    linarith

end B0157

module

public import B0180.Lattice.ChainScan
public import B0180.Lattice.Heights
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open B0041

namespace B0180

open Finset

variable {d : ℕ} [NeZero d] (Λ : AddSubgroup (Fin d → ℤ))

noncomputable def scaledLam (i : ℕ) (z : Fin d → ℤ) : ℤ :=
  elimDen (cv Λ) i * elimNum (cv Λ) i z (maxIndex (elimNum (cv Λ) i (cv Λ i)))

variable {Λ}

theorem elimDen_ne_zero_of_out {i : ℕ} (ho : Out Λ (Wc Λ i)) : elimDen (cv Λ) i ≠ 0 :=
  elimDen_ne_zero (cv Λ) ((hasPivots_succ ho).mono _ (Nat.le_succ i))

theorem lam_eq_scaledLam {i : ℕ} (ho : Out Λ (Wc Λ i)) (z : Fin d → ℤ) :
    lam (cv Λ) i (toQ z) = (scaledLam Λ i z : ℚ) / (elimDen (cv Λ) i : ℚ) ^ 2 := by
  have hD : (elimDen (cv Λ) i : ℚ) ≠ 0 := by exact_mod_cast elimDen_ne_zero_of_out ho
  rw [lam_toQ_eq (cv Λ) (hasPivots_succ ho) z]
  unfold scaledLam
  push_cast
  field_simp

theorem mem_Hs_succ_iff {i : ℕ} (ho : Out Λ (Wc Λ i)) {h : Fin d → ℤ} :
    h ∈ Hs Λ (i + 1) ↔ h ∈ Λ ∧ elimNum (cv Λ) (i + 1) h = 0 := by
  rw [mem_Hs, ← Wsp_cv, mem_Wsp_iff_elimNum (cv Λ) (hasPivots_succ ho)]

theorem ht_eq_of {i : ℕ} (ho : Out Λ (Wc Λ i)) {h₀ : Fin d → ℤ} (hh₀ : h₀ ∈ Hs Λ (i + 1))
    (hpos : 0 < scaledLam Λ i h₀)
    (hmin : ∀ h ∈ Hs Λ (i + 1), nrm h ≤ 2 ^ (i + 1) * cl Λ i → 0 < scaledLam Λ i h →
      scaledLam Λ i h₀ ≤ scaledLam Λ i h) :
    ht Λ i = (scaledLam Λ i h₀ : ℚ) / (elimDen (cv Λ) i : ℚ) ^ 2 := by
  have hD : (elimDen (cv Λ) i : ℚ) ≠ 0 := by exact_mod_cast elimDen_ne_zero_of_out ho
  have hD2 : (0 : ℚ) < (elimDen (cv Λ) i : ℚ) ^ 2 := by positivity
  have hht := ht_pos ho
  obtain ⟨h₁, hh₁, hl₁, hn₁⟩ := exists_short_gen ho
  have hs₁ : 0 < scaledLam Λ i h₁ := by
    have := lam_eq_scaledLam ho h₁
    rw [hl₁] at this
    have h' : (0 : ℚ) < (scaledLam Λ i h₁ : ℚ) / (elimDen (cv Λ) i : ℚ) ^ 2 := this ▸ hht
    have := (div_pos_iff_of_pos_right hD2).1 h'
    exact_mod_cast this
  have hle : (scaledLam Λ i h₀ : ℚ) ≤ scaledLam Λ i h₁ := by
    exact_mod_cast hmin h₁ hh₁ hn₁ hs₁
  have hl₀ := lam_eq_scaledLam ho h₀
  have hlam₀ : lam (cv Λ) i (toQ h₀) ≤ ht Λ i := by
    rw [hl₀, ← hl₁, lam_eq_scaledLam ho h₁]
    exact div_le_div_of_nonneg_right hle hD2.le
  have hlam₀pos : 0 < lam (cv Λ) i (toQ h₀) := by
    rw [hl₀]
    exact div_pos (by exact_mod_cast hpos) hD2
  obtain ⟨k, hk⟩ := (ht_spec ho).2.1 h₀ hh₀
  have hk1 : (1 : ℚ) ≤ k := by
    have : (0 : ℚ) < k := by
      by_contra hc
      push Not at hc
      have : (k : ℚ) * ht Λ i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hht.le
      linarith
    have : (0 : ℤ) < k := by exact_mod_cast this
    exact_mod_cast this
  have : ht Λ i ≤ lam (cv Λ) i (toQ h₀) := by
    rw [hk]
    nlinarith
  rw [← hl₀]
  linarith

theorem hv_eq_of {i : ℕ} (ho : Out Λ (Wc Λ i)) {h₀ : Fin d → ℤ}
    (hht : ht Λ i = (scaledLam Λ i h₀ : ℚ) / (elimDen (cv Λ) i : ℚ) ^ 2) :
    hv Λ i = minNormLex fun h => h ∈ Hs Λ (i + 1) ∧ scaledLam Λ i h = scaledLam Λ i h₀ ∧
      nrm h ≤ 2 ^ (i + 1) * cl Λ i := by
  have hD : (elimDen (cv Λ) i : ℚ) ≠ 0 := by exact_mod_cast elimDen_ne_zero_of_out ho
  have hD2 : (elimDen (cv Λ) i : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  unfold hv
  congr 1
  funext h
  rw [lam_eq_scaledLam ho h, hht, div_left_inj₀ hD2]
  norm_cast

end B0180

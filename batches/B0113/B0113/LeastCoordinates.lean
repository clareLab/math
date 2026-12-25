module

public import B0113.Packing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace B0113

open Finset

def exponentSet (R h r : ℕ) : Set ℕ := {t | h + 2 * r + 2 ≤ 2 ^ t ∧ h + 1 ≤ t ^ (R - 1)}

theorem exponent_exists {R : ℕ} (hR : 2 ≤ R) (h r : ℕ) : ∃ g, IsLeast (exponentSet R h r) g := by
  have hmem : h + 2 * r + 1 ∈ exponentSet R h r := by
    constructor
    · have : h + 2 * r + 1 < 2 ^ (h + 2 * r + 1) := Nat.lt_two_pow_self
      omega
    · calc h + 1 ≤ (h + 2 * r + 1) ^ 1 := by rw [pow_one]; omega
        _ ≤ (h + 2 * r + 1) ^ (R - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  classical
  exact ⟨Nat.find ⟨_, hmem⟩, Nat.find_spec ⟨_, hmem⟩, fun t ht => Nat.find_min' _ ht⟩

theorem exponent_le_clog {R h r N g : ℕ} (hg : IsLeast (exponentSet R h r) g)
    (hN : Feasible R h r N) : g ≤ Nat.clog 2 N + 1 := by
  obtain ⟨f, hf, hrob⟩ := hN
  have hcard := card_le_of_dependsOn (dependsOn_univ f) hrob
  rw [card_univ, Fintype.card_fin] at hcard
  have hNL : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have h1 := batch_coordinate_lower_bound (Ω := Fin N) (by rw [Fintype.card_fin]; exact hNL) (R - 1)
    h r f hrob hf
  apply hg.2
  refine ⟨?_, h1⟩
  rw [pow_succ]
  omega

theorem least_coordinates_of_upper {R h r : ℕ} (hR : 2 ≤ R)
    (hup : ∀ g, IsLeast (exponentSet R h r) g →
      ∃ N, Feasible R h r N ∧ Nat.clog 2 N ≤ 180000 * 2 ^ (R - 2) * g) :
    ∃ n g : ℕ, IsLeast {N | Feasible R h r N} n ∧
      IsLeast {t | h + 2 * r + 2 ≤ 2 ^ t ∧ h + 1 ≤ t ^ (R - 1)} g ∧
        g ≤ Nat.clog 2 n + 1 ∧ Nat.clog 2 n ≤ 180000 * 2 ^ (R - 2) * g := by
  obtain ⟨g, hg⟩ := exponent_exists hR h r
  obtain ⟨N, hN, hlog⟩ := hup g hg
  classical
  have hn : IsLeast {N | Feasible R h r N} (Nat.find ⟨N, hN⟩) :=
    ⟨Nat.find_spec ⟨N, hN⟩, fun m hm => Nat.find_min' _ hm⟩
  exact ⟨_, g, hn, hg, exponent_le_clog hg hn.1,
    (Nat.clog_mono_right 2 (hn.2 hN)).trans hlog⟩

theorem exponent_real_bounds {R h r g : ℕ} (hR : 2 ≤ R) (hg : IsLeast (exponentSet R h r) g) :
    1 ≤ max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) ∧
      max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) ≤ g ∧
        (g : ℝ) ≤ max (Real.logb 2 (h + 2 * r + 2))
          ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) + 1 := by
  set M := max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) with hM
  have hR1 : ((R : ℝ) - 1) = ((R - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
  have hk : R - 1 ≠ 0 := by omega
  have hexp : (1 : ℝ) / ((R : ℝ) - 1) = ((R - 1 : ℕ) : ℝ)⁻¹ := by rw [hR1, one_div]
  have hq : (0 : ℝ) < h + 2 * r + 2 := by positivity
  have hlog_le : ∀ t : ℕ, Real.logb 2 (h + 2 * r + 2) ≤ t ↔ h + 2 * r + 2 ≤ 2 ^ t := by
    intro t
    rw [Real.logb_le_iff_le_rpow (by norm_num) hq, Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have hroot_le : ∀ t : ℕ, (h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1)) ≤ t ↔ h + 1 ≤ t ^ (R - 1) := by
    intro t
    rw [hexp]
    constructor
    · intro ht
      have h0 : (0 : ℝ) ≤ (h + 1 : ℝ) ^ ((R - 1 : ℕ) : ℝ)⁻¹ := by positivity
      have := pow_le_pow_left₀ h0 ht (R - 1)
      rw [Real.rpow_inv_natCast_pow (by positivity) hk] at this
      exact_mod_cast this
    · intro ht
      have ht' : ((h + 1 : ℕ) : ℝ) ≤ ((t ^ (R - 1) : ℕ) : ℝ) := by exact_mod_cast ht
      push_cast at ht'
      have := Real.rpow_le_rpow (by positivity) ht' (by positivity : (0 : ℝ) ≤ ((R - 1 : ℕ) : ℝ)⁻¹)
      rwa [Real.pow_rpow_inv_natCast (by positivity) hk] at this
  have hMg : M ≤ g := max_le ((hlog_le g).mpr hg.1.1) ((hroot_le g).mpr hg.1.2)
  have hM1 : 1 ≤ M := by
    refine le_max_of_le_left ?_
    rw [Real.le_logb_iff_rpow_le (by norm_num) hq, Real.rpow_one]
    linarith
  refine ⟨hM1, hMg, ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hmem : ⌈M⌉₊ ∈ exponentSet R h r :=
    ⟨(hlog_le _).mp ((le_max_left _ _).trans (Nat.le_ceil M)),
      (hroot_le _).mp ((le_max_right _ _).trans (Nat.le_ceil M))⟩
  have h1 : (g : ℝ) ≤ ⌈M⌉₊ := by exact_mod_cast hg.2 hmem
  linarith [Nat.ceil_lt_add_one hM0]

theorem least_coordinates_closed_of_upper {R h r : ℕ} (hR : 2 ≤ R)
    (hup : ∀ g, IsLeast (exponentSet R h r) g →
      ∃ N, Feasible R h r N ∧ Nat.clog 2 N ≤ 180000 * 2 ^ (R - 2) * g) :
    ∃ n : ℕ, IsLeast {N | Feasible R h r N} n ∧
      max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) ≤
        (Nat.clog 2 n : ℝ) + 1 ∧
      (Nat.clog 2 n : ℝ) + 1 ≤ (180000 * 2 ^ (R - 1) + 1) *
        max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1))) := by
  obtain ⟨n, g, hn, hg, hlo, hhi⟩ := least_coordinates_of_upper hR hup
  obtain ⟨hM1, hMg, hgM⟩ := exponent_real_bounds hR hg
  set M := max (Real.logb 2 (h + 2 * r + 2)) ((h + 1 : ℝ) ^ ((1 : ℝ) / ((R : ℝ) - 1)))
  refine ⟨n, hn, ?_, ?_⟩
  · have : (g : ℝ) ≤ (Nat.clog 2 n : ℝ) + 1 := by exact_mod_cast hlo
    linarith
  · have hhi' : (Nat.clog 2 n : ℝ) ≤ 180000 * 2 ^ (R - 2) * g := by exact_mod_cast hhi
    have hpow : (2 : ℝ) ^ (R - 1) = 2 * 2 ^ (R - 2) := by
      rw [show R - 1 = R - 2 + 1 by omega, pow_succ]
      ring
    have hK : (0 : ℝ) ≤ 180000 * 2 ^ (R - 2) := by positivity
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_left hgM hK]

end B0113

module

public import B0198.Arithmetic.IdealHarmonic

public section

namespace B0198.Arithmetic

open Finset NumberField Filter
open scoped Classical Topology

variable {K : Type*} [Field K] [NumberField K]

theorem squarefree_linear_lower (K : Type*) [Field K] [NumberField K] :
    ∃ a : ℝ, 0 < a ∧ ∀ Y : ℝ, 1 ≤ Y →
      a * Y ≤ ((idealsUpTo K Y).filter (fun I => Squarefree I.val)).card := by
  let m : IntegralIdeal K := 1
  obtain ⟨c, hc, he⟩ := squarefree_rayCount_limit m
  have ht := he m (show IsCoprime m.val m.val from isCoprime_one_right)
  obtain ⟨T, hh⟩ := eventually_atTop.mp (ht.eventually (lt_mem_nhds (half_lt_self hc)))
  let B := max T 1
  have hb : 0 < B := one_pos.trans_le (le_max_right _ _)
  refine ⟨min (c / 2) B⁻¹, lt_min (half_pos hc) (inv_pos.mpr hb), fun Y hy => ?_⟩
  have hp := one_pos.trans_le hy
  rcases le_total Y B with h | h
  · have hu : min (c / 2) B⁻¹ * Y ≤ 1 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.le).trans
        ((inv_mul_le_iff₀ hb).mpr (by simpa using h))
    refine hu.trans (Nat.one_le_cast.mpr (card_pos.mpr ⟨1, mem_filter.mpr ⟨?_, ?_⟩⟩))
    · rw [mem_idealsUpTo hp.le]
      simpa [idealNorm] using hy
    · exact squarefree_one
  · have hr := (lt_div_iff₀ hp).mp (hh Y ((le_max_left _ _).trans h))
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le).trans
      (hr.le.trans (Nat.cast_le.mpr (card_le_card ?_)))
    intro I hi
    obtain ⟨hi', hs, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi', hs⟩

theorem idealSublevel_upper {b : ℝ}
    (h : ∀ Y : ℝ, 0 ≤ Y → ((idealsUpTo K Y).card : ℝ) ≤ b * Y)
    (P : IntegralIdeal K → Prop) (n : ℕ) :
    ((idealSublevel P n).card : ℝ) ≤ b * n :=
  (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (h n (Nat.cast_nonneg _))

theorem squarefree_harmonic_lower (K : Type*) [Field K] [NumberField K] :
    ∃ a : ℝ, 0 < a ∧ ∀ Y : ℝ, 1 ≤ Y →
      a * Real.log Y ≤ idealHarmonic (fun I : IntegralIdeal K => Squarefree I.val) ⌊Y⌋₊ := by
  obtain ⟨a, ha, hl⟩ := squarefree_linear_lower K
  obtain ⟨b, _, hu⟩ := idealCount_linear_bound K
  refine ⟨a, ha, fun Y hy => ?_⟩
  refine (mul_le_mul_of_nonneg_left (log_le_harmonic_floor Y (zero_le_one.trans hy)) ha.le).trans
    (idealHarmonic_bounds _ a b ?_ (idealSublevel_upper hu _) _).1
  intro n
  rcases n with _ | n
  · simp
  · exact hl _ (Nat.one_le_cast.mpr (Nat.succ_pos _))

theorem harmonic_upper (K : Type*) [Field K] [NumberField K] :
    ∃ b : ℝ, 0 < b ∧ ∀ Y : ℝ, 1 ≤ Y →
      idealHarmonic (fun _ : IntegralIdeal K => True) ⌊Y⌋₊ ≤ b * (1 + Real.log Y) := by
  obtain ⟨b, hb, hu⟩ := idealCount_linear_bound K
  refine ⟨b, hb, fun Y hy => ?_⟩
  exact (idealHarmonic_bounds _ 0 b (by simp) (idealSublevel_upper hu _) _).2.trans
    (mul_le_mul_of_nonneg_left (harmonic_floor_le_one_add_log Y hy) hb.le)

end B0198.Arithmetic

module

public import B0126.Round.Serial
public import B0126.Round.Pipeline
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0126

open B0073 B0073.Network Filter Topology
open scoped ENNReal

namespace Network

theorem roundCapacity_eq_linearCodingCapacity (N : B0073.Network) (F : Type*) [Field F] :
    Network.roundCapacity N F = N.linearCodingCapacity F := by
  refine le_antisymm roundCapacity_le_linearCodingCapacity ?_
  unfold linearCodingCapacity
  refine iSup₂_le fun k n => iSup₂_le fun hn h => ?_
  obtain ⟨C, hC, hload⟩ := h
  have hf : ∀ B : ℕ, ENNReal.ofReal ((B : ℝ) / (B + C.length) * ((k : ℝ) / n)) ≤
      Network.roundCapacity N F := by
    intro B
    rcases Nat.eq_zero_or_pos B with rfl | hB
    · simp
    · have hT : 0 < (C.length + B) * n := Nat.mul_pos (by omega) hn
      have hr := roundAchievesRate_of_code hn hC hload B
      have hTr : (0 : ℝ) < ((C.length + B) * n : ℕ) := Nat.cast_pos.mpr hT
      have heq : ENNReal.ofReal ((B : ℝ) / (B + C.length) * ((k : ℝ) / n)) =
          ((B * k : ℕ) : ℝ≥0∞) / (((C.length + B) * n : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast (B * k), ← ENNReal.ofReal_natCast ((C.length + B) * n),
          ← ENNReal.ofReal_div_of_pos hTr]
        congr 1
        push_cast
        rw [div_mul_div_comm, add_comm (B : ℝ)]
      rw [heq]
      unfold Network.roundCapacity
      exact le_iSup₂_of_le (B * k) ((C.length + B) * n) (le_iSup₂_of_le hT hr le_rfl)
  have ht : Tendsto (fun B : ℕ => ENNReal.ofReal ((B : ℝ) / (B + C.length) * ((k : ℝ) / n)))
      atTop (𝓝 (ENNReal.ofReal (1 * ((k : ℝ) / n)))) :=
    ENNReal.tendsto_ofReal ((tendsto_natCast_div_add_atTop (C.length : ℝ)).mul_const _)
  have hlim : ENNReal.ofReal (1 * ((k : ℝ) / n)) = (k : ℝ≥0∞) / n := by
    rw [one_mul, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  rw [← hlim]
  exact le_of_tendsto' ht hf

end Network

end B0126

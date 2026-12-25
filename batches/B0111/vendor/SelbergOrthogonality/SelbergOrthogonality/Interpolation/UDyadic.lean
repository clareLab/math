module

public import SelbergOrthogonality.Interpolation.ESum

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical ENNReal

namespace Selberg.Interpolation

namespace Data

variable (D : Data)

theorem mem_retSet (hL : 1 ≤ D.L) {a : ℕ} {ij : ℕ × ℕ}
    (h : mainLevels.Retained (D.bigP a) ij.1 ij.2) : ij ∈ D.retSet a := by
  have hi : ij.1 ≤ 7 := h.1
  have hP1 : 1 ≤ D.bigP a := by
    have := D.bigP_ge hL a
    have : (1 : ℝ) ≤ D.L := by exact_mod_cast hL
    linarith
  unfold retSet
  rw [mem_filter, mem_product, Finset.mem_range, Finset.mem_range]
  exact ⟨⟨by omega, (reached_lt h.2.1).trans_le (count_le7 hP1 hi)⟩, h⟩

theorem dyadic_E {h : ℝ → ℂ} (_hh : Measurable h) {G Cul T : ℝ} (hG : 0 ≤ G) (hT : 0 ≤ T)
    (_hCul : 0 ≤ Cul) (hL : 1 ≤ D.L) (a : ℕ)
    (hbound : ∀ I : Idx, D.Retained I → ∀ y ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
      ‖h y‖ ≤ G * D.bigP I.1 ^ (-lam I.2.1 - 4 / 1000) * T)
    (hul : ∀ i, ∑ _ij ∈ (D.retSet a).filter (fun ij => ij.1 = i), mainLevels.len (D.bigP a) i ≤
      Cul * D.bigP a ^ lam i) :
    ∫⁻ y in Ico (D.bigP a) (2 * D.bigP a), ‖h y‖ₑ ≤
      ENNReal.ofReal (8 * Cul * G * D.bigP a ^ (-(4 / 1000) : ℝ) * T) := by
  set P := D.bigP a with hPd
  have hP1 : 1 ≤ P := by
    have := D.bigP_ge hL a
    have : (1 : ℝ) ≤ D.L := by exact_mod_cast hL
    linarith
  have hP0 : 0 < P := by linarith
  set c : ℕ × ℕ → ℝ := fun ij => G * P ^ (-lam ij.1 - 4 / 1000) * T with hcd
  have hc0 : ∀ ij, 0 ≤ c ij := fun ij => by simp only [hcd]; positivity
  have hb' : ∀ ij : ℕ × ℕ, mainLevels.Retained P ij.1 ij.2 → ∀ y ∈ mainLevels.piece P ij.1 ij.2,
      ‖h y‖ ≤ c ij := fun ij hr y hy => hbound (a, ij) hr y hy
  have hpt : ∀ y, (Ico P (2 * P)).indicator (fun y => ‖h y‖ₑ) y ≤
      ∑ ij ∈ D.retSet a, (mainLevels.piece P ij.1 ij.2).indicator (fun _ => ENNReal.ofReal (c ij)) y := by
    intro y
    by_cases hy : y ∈ Ico P (2 * P)
    · rw [indicator_of_mem hy]
      obtain ⟨ij, ⟨hr, hpi⟩, -⟩ := mainLevels.exists_unique_retained hP1 hy
      have hmem : ij ∈ D.retSet a := D.mem_retSet hL hr
      have h1 : ‖h y‖ₑ ≤ ENNReal.ofReal (c ij) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hb' ij hr y hpi)
      have h2 : (mainLevels.piece P ij.1 ij.2).indicator (fun _ => ENNReal.ofReal (c ij)) y =
          ENNReal.ofReal (c ij) := indicator_of_mem hpi _
      have h3 := Finset.single_le_sum (s := D.retSet a)
        (f := fun ij' => (mainLevels.piece P ij'.1 ij'.2).indicator (fun _ => ENNReal.ofReal (c ij')) y)
        (fun _ _ => zero_le) hmem
      rw [h2] at h3
      exact h1.trans h3
    · rw [indicator_of_notMem hy]
      exact zero_le
  have hvol : ∀ ij : ℕ × ℕ, volume (mainLevels.piece P ij.1 ij.2) =
      ENNReal.ofReal (mainLevels.len P ij.1) := by
    intro ij
    unfold Levels.piece
    rw [Real.volume_Ico]
    congr 1
    ring
  calc ∫⁻ y in Ico P (2 * P), ‖h y‖ₑ
      = ∫⁻ y, (Ico P (2 * P)).indicator (fun y => ‖h y‖ₑ) y := (lintegral_indicator measurableSet_Ico _).symm
    _ ≤ ∫⁻ y, ∑ ij ∈ D.retSet a,
          (mainLevels.piece P ij.1 ij.2).indicator (fun _ => ENNReal.ofReal (c ij)) y := lintegral_mono hpt
    _ = ∑ ij ∈ D.retSet a, ∫⁻ y,
          (mainLevels.piece P ij.1 ij.2).indicator (fun _ => ENNReal.ofReal (c ij)) y :=
        lintegral_finsetSum _ fun ij _ => measurable_const.indicator measurableSet_Ico
    _ = ∑ ij ∈ D.retSet a, ENNReal.ofReal (c ij * mainLevels.len P ij.1) := by
        refine sum_congr rfl fun ij _ => ?_
        have hms : MeasurableSet (mainLevels.piece P ij.1 ij.2) := measurableSet_Ico
        rw [lintegral_indicator_const hms, hvol, ← ENNReal.ofReal_mul (hc0 ij)]
    _ = ENNReal.ofReal (∑ ij ∈ D.retSet a, c ij * mainLevels.len P ij.1) :=
        (ENNReal.ofReal_sum_of_nonneg fun ij _ => mul_nonneg (hc0 ij) (mainLevels.len_pos hP0 _).le).symm
    _ ≤ ENNReal.ofReal (8 * Cul * G * P ^ (-(4 / 1000) : ℝ) * T) := by
        apply ENNReal.ofReal_le_ofReal
        have hmaps : ∀ ij ∈ D.retSet a, ij.1 ∈ range 8 := by
          intro ij hij
          unfold retSet at hij
          rw [mem_filter, mem_product] at hij
          exact hij.1.1
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        have hterm : ∀ i ∈ range 8, ∑ ij ∈ (D.retSet a).filter (fun ij => ij.1 = i),
            c ij * mainLevels.len P ij.1 ≤ Cul * G * P ^ (-(4 / 1000) : ℝ) * T := by
          intro i _
          have e : ∑ ij ∈ (D.retSet a).filter (fun ij => ij.1 = i), c ij * mainLevels.len P ij.1 =
              G * P ^ (-lam i - 4 / 1000) * T *
                ∑ _ij ∈ (D.retSet a).filter (fun ij => ij.1 = i), mainLevels.len P i := by
            rw [Finset.mul_sum]
            refine sum_congr rfl fun ij hij => ?_
            simp only [hcd]
            rw [(mem_filter.mp hij).2]
          rw [e]
          have hcoef : 0 ≤ G * P ^ (-lam i - 4 / 1000) * T := by positivity
          calc G * P ^ (-lam i - 4 / 1000) * T *
                ∑ _ij ∈ (D.retSet a).filter (fun ij => ij.1 = i), mainLevels.len P i
              ≤ G * P ^ (-lam i - 4 / 1000) * T * (Cul * P ^ lam i) :=
                mul_le_mul_of_nonneg_left (hul i) hcoef
            _ = Cul * G * (P ^ (-lam i - 4 / 1000) * P ^ lam i) * T := by ring
            _ = Cul * G * P ^ (-(4 / 1000) : ℝ) * T := by
                rw [← rpow_add hP0, show -lam i - 4 / 1000 + lam i = -(4 / 1000 : ℝ) by ring]
        refine (sum_le_sum hterm).trans (le_of_eq ?_)
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

end Data

end Selberg.Interpolation

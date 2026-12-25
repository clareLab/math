module

public import SelbergOrthogonality.FixedPoint.MasterGlue
public import SelbergOrthogonality.Interpolation.ULevels
public import SelbergOrthogonality.ShortPrimes.Main
public import SelbergOrthogonality.Interpolation.Conj

@[expose] public section

noncomputable section

open Finset Real
open scoped ComplexConjugate
open Selberg.Interpolation

namespace Selberg.FixedPoint

theorem gram_eventually : ∃ L₂ : ℕ, 3 ≤ L₂ ∧ ∀ L : ℕ, L₂ ≤ L → ∀ I, RetI L I →
    ∀ r r', |(gram 2 (Xof L I) (Hof L I))⁻¹ r r'| ≤ gramK := by
  obtain ⟨P₀, -, hP₀⟩ := piece_gram
  obtain ⟨P₁, -, hP₁⟩ := level0_admissible ShortPrimes.errPsi_le
  refine ⟨max ⌈P₀⌉₊ ⌈P₁⌉₊ + 3, by omega, fun L hL I hI => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hP := lvP_ge (L := L) I.1
  have hLP₀ : P₀ ≤ L := (Nat.le_ceil P₀).trans (by exact_mod_cast (show ⌈P₀⌉₊ ≤ L by omega))
  have hLP₁ : P₁ ≤ L := (Nat.le_ceil P₁).trans (by exact_mod_cast (show ⌈P₁⌉₊ ≤ L by omega))
  have hret := retFin_retained hI
  have hadm := Levels.admissible_of_reached (lvP_one hL1 I.1) (hP₁ _ (hLP₁.trans hP)) _ _ hret.2.1
  convert (hP₀ _ (hLP₀.trans hP) _ _ hret.1 (reached_lt hret.2.1) hadm).2.1 <;> rfl

open scoped Classical in
theorem dop_bound {L : ℕ} (hL3 : 3 ≤ L)
    (hg : ∀ I, RetI L I → ∀ r r', |(gram 2 (Xof L I) (Hof L I))⁻¹ r r'| ≤ gramK)
    (I : Idx) (n : ℕ) (z : Fin 2 → ℂ) :
    ‖dop L I n z‖ ≤
      (if InPiece L I n then 4 * gramK * log (Xof L I) / Hof L I else 0) * ‖z‖ := by
  by_cases h : InPiece L I n
  · rw [ite_eq_left h]
    have hL1 : 1 ≤ L := by omega
    have hL3r : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    have hX : (L : ℝ) ≤ Xof L I := xof_ge hL1 h.1
    exact dop_norm_le h (by linarith) (hof_pos hL1 h.1) (by convert hg I h.1) z
  · rw [ite_eq_right h, dop_zero h, LinearMap.zero_apply, norm_zero, zero_mul]

open scoped Classical in
theorem dop_star (L : ℕ) (I : Idx) (n : ℕ) (z : Fin 2 → ℂ) :
    dop L I n (star z) = conj (dop L I n z) := by
  unfold dop
  by_cases h : InPiece L I n
  · rw [ite_eq_left h, recoverLin_apply, recoverLin_apply, recover_star]
  · rw [ite_eq_right h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem ul_bound : ∃ Cul : ℝ, 0 ≤ Cul ∧ ∃ L₃ : ℕ, 3 ≤ L₃ ∧ ∀ L : ℕ, L₃ ≤ L → ∀ a i : ℕ,
    ∑ _ij ∈ (retFin L a).filter (fun ij => ij.1 = i), mainLevels.len (lvP L a) i ≤
      Cul * lvP L a ^ lam i :=
  ulevels_fin ShortPrimes.errPsi_le (fun _ _ h1 h2 => ShortPrimes.delta_meanSquare_le h1 h2)

end Selberg.FixedPoint

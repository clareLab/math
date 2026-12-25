module

public import SelbergOrthogonality.Interpolation.ELin

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical

namespace Selberg.Interpolation

theorem lam_nonneg (i : ℕ) : 0 ≤ lam i := by
  unfold lam
  split_ifs
  · have : (0 : ℝ) ≤ mainLevels.u i := mainLevels.nonneg.trans (mainLevels.mono.monotone (Nat.zero_le i))
    linarith
  · norm_num

theorem geomS_nonneg : 0 ≤ geomS := tsum_nonneg fun j => by positivity

theorem errK_nonneg {C1 C2 C3 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) :
    0 ≤ errK C1 C2 C3 := by
  have hWin := kapWindowBound_nonneg
  unfold errK gramK
  positivity

theorem E_hyp {d : ℕ} (hd : 3 ≤ d) {ε C1 C2 C3 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    ∃ P₀ : ℝ, 1 < P₀ ∧ ∃ KE : ℝ, 0 ≤ KE ∧ ∀ D : Data, D.d = d → P₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 →
      ∀ f : ℝ → ℂ, IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Ioi 0) →
      AEStronglyMeasurable f (volume.restrict (Ioi 0)) →
        D.Summ f ∧ ∀ x : ℝ, ‖D.E f x‖ ≤ KE * testNorm constructionVarpi f := by
  obtain ⟨P₀, hP₀, hpt⟩ := piece_terms hC1 hC2 hC3 hε0 hε
  obtain ⟨P₁, hP₁, hsup⟩ := manyerror_sup hC1 hC2 hC3 hε0 hε
  obtain ⟨CR, hCR, hone⟩ := one_terms (C1 := C1) hd hC2 hC3 hε0 hε
  obtain ⟨K1, hK1, hE1⟩ := manyerror_one (C1 := C1) hd hC2 hC3 hε0 hε
  have hek := errK_nonneg hC1 hC2 hC3
  have hg := geomS_nonneg
  refine ⟨max P₀ P₁, lt_of_lt_of_le hP₀ (le_max_left _ _), K1 + errK C1 C2 C3 * geomS,
    by positivity, fun D hdD hL hadm h f hf hfm => ?_⟩
  have hL0 : P₀ ≤ D.L := (le_max_left _ _).trans hL
  have hL1' : P₁ ≤ D.L := (le_max_right _ _).trans hL
  have hL1 : 1 ≤ D.L := by
    have : (1 : ℝ) ≤ D.L := hP₀.le.trans hL0
    exact_mod_cast this
  have hd' : 3 ≤ D.d := hdD ▸ hd
  have hT := testNorm_nonneg f
  refine ⟨⟨?_, fun I hI x hx => ?_⟩, fun x => ?_⟩
  · have hsum1 : Summable fun j : ℕ => (if j = 0 then C3 * CR * testNorm constructionVarpi f else 0) := by
      apply summable_of_ne_finset_zero (s := {0})
      intro j hj
      rw [Finset.mem_singleton] at hj
      rw [ite_eq_right hj]
    have hsum2 : Summable fun j : ℕ => (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) *
        testNorm constructionVarpi f := (geom_summable.mul_left _).mul_right _
    exact Summable.of_norm_bounded (hsum1.add hsum2) (hone D hdD hL1 h f hf hfm)
  · exact Summable.of_norm_bounded
      ((geom_summable.mul_left (errK C1 C2 C3 * D.X I ^ (-lam I.2.1 - 4 / 1000))).mul_right
        (testNorm constructionVarpi f))
      (fun j => (hpt D hd' hL0 hadm h f hf hfm I hI x hx j).trans (le_of_eq (by ring)))
  · by_cases hx1 : x = 1
    · subst hx1
      refine (hE1 D hdD hL1 h f hf hfm).trans ?_
      have : 0 ≤ errK C1 C2 C3 * geomS * testNorm constructionVarpi f := by positivity
      nlinarith
    · rcases lt_or_ge x D.L with hxL | hxL
      · unfold Data.E
        rw [ite_eq_right hx1, D.pieceSum_low _ hxL, norm_zero]
        positivity
      · obtain ⟨I, hI, hxI⟩ := D.exists_piece hL1 hxL
        refine (hsup D hd' hL1' hadm h f hf hfm I hI x hxI).trans ?_
        have hP : (1 : ℝ) ≤ D.X I := by
          have hb := D.bigP_ge hL1 I.1
          have hP0 : 0 < D.bigP I.1 := lt_of_lt_of_le (by exact_mod_cast hL1) hb
          have := mainLevels.left_ge hP0 I.2.1 I.2.2
          have : (1 : ℝ) ≤ D.L := by exact_mod_cast hL1
          unfold Data.X
          linarith
        have hx1' : D.X I ^ (-lam I.2.1 - 4 / 1000) ≤ 1 :=
          rpow_le_one_of_one_le_of_nonpos hP (by have := lam_nonneg I.2.1; linarith)
        have h0 : 0 ≤ D.X I ^ (-lam I.2.1 - 4 / 1000) := by positivity
        have : errK C1 C2 C3 * geomS * D.X I ^ (-lam I.2.1 - 4 / 1000) * testNorm constructionVarpi f ≤
            errK C1 C2 C3 * geomS * 1 * testNorm constructionVarpi f := by gcongr
        nlinarith

end Selberg.Interpolation

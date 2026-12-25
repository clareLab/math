module

public import SelbergOrthogonality.Interpolation.ManyError

@[expose] public section

noncomputable section

open Finset Real MeasureTheory

namespace Selberg.Interpolation

theorem reached_lt {P : ℝ} {i j : ℕ} (h : mainLevels.Reached P i j) : j < mainLevels.count P i := by
  cases i with
  | zero => exact h
  | succ i => exact h.1

theorem count_le7 {P : ℝ} (hP : 1 ≤ P) {i : ℕ} (hi : i ≤ 7) :
    mainLevels.count P i ≤ mainLevels.count P 7 := by
  unfold Levels.count
  exact Nat.pow_le_pow_right (by norm_num) (mainLevels.expo_mono hP hi)

theorem len_le_P {P : ℝ} (hP : 0 < P) (i : ℕ) : mainLevels.len P i ≤ P := by
  unfold Levels.len
  exact div_le_self hP.le (one_le_pow₀ (by norm_num))

theorem len_le_two {P : ℝ} (hP : 1 ≤ P) (i : ℕ) :
    mainLevels.len P i ≤ 2 * P ^ (1 - mainLevels.u i) := by
  have hP0 : 0 < P := by linarith
  have hu : 0 ≤ mainLevels.u i := mainLevels.nonneg.trans (mainLevels.mono.monotone (Nat.zero_le i))
  have h1 : mainLevels.u i * Real.logb 2 P < (mainLevels.expo P i : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have h2 : P ^ mainLevels.u i < 2 * (2 : ℝ) ^ mainLevels.expo P i := by
    calc P ^ mainLevels.u i = (2 : ℝ) ^ (mainLevels.u i * Real.logb 2 P) := by
          rw [mul_comm, rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_logb two_pos (by norm_num) hP0]
      _ < (2 : ℝ) ^ ((mainLevels.expo P i : ℝ) + 1) := rpow_lt_rpow_of_exponent_lt (by norm_num) h1
      _ = 2 * (2 : ℝ) ^ mainLevels.expo P i := by
          rw [rpow_add two_pos, rpow_natCast, rpow_one]; ring
  unfold Levels.len
  rw [div_le_iff₀ (by positivity), rpow_sub hP0, rpow_one]
  have hPu : 0 < P ^ mainLevels.u i := rpow_pos_of_pos hP0 _
  rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hPu]
  nlinarith

namespace Data

variable (D : Data)

theorem bigP_ge (_hL : 1 ≤ D.L) (a : ℕ) : (D.L : ℝ) ≤ D.bigP a := by
  unfold bigP
  have : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have hL0 : (0 : ℝ) ≤ D.L := Nat.cast_nonneg _
  nlinarith

theorem scale_eq (hL : 1 ≤ D.L) {a : ℕ} {x : ℝ} (h1 : D.bigP a ≤ x) (h2 : x < 2 * D.bigP a) :
    D.scale x = a := by
  have hL0 : (0 : ℝ) < D.L := by exact_mod_cast hL
  have hxL : (2 : ℝ) ^ a ≤ x / D.L := by
    rw [le_div_iff₀ hL0]; unfold bigP at h1; linarith
  have hxL2 : x / D.L < (2 : ℝ) ^ (a + 1) := by
    rw [div_lt_iff₀ hL0, pow_succ]; unfold bigP at h2; linarith
  have hx0 : 0 < x / D.L := lt_of_lt_of_le (by positivity) hxL
  unfold scale
  rw [Nat.floor_eq_iff (Real.logb_nonneg one_lt_two (le_trans (one_le_pow₀ (by norm_num)) hxL))]
  constructor
  · rw [Real.le_logb_iff_rpow_le one_lt_two hx0, rpow_natCast]; exact hxL
  · rw [Real.logb_lt_iff_lt_rpow one_lt_two hx0]
    have : ((a : ℝ) + 1) = ((a + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, rpow_natCast]; exact hxL2

theorem piece_bounds (hL : 1 ≤ D.L) {I : Idx} (hI : D.Retained I) {x : ℝ}
    (hx : x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2) :
    D.bigP I.1 ≤ x ∧ x < 2 * D.bigP I.1 := by
  have hP0 : 0 < D.bigP I.1 := lt_of_lt_of_le (by exact_mod_cast hL) (D.bigP_ge hL I.1)
  have hj := reached_lt hI.2.1
  exact ⟨(mainLevels.left_ge hP0 _ _).trans hx.1, hx.2.trans_le (mainLevels.right_le hP0 hj)⟩

theorem pieceSum_eq (hL : 1 ≤ D.L) (F : Idx → ℝ → ℂ) {I : Idx} (hI : D.Retained I) {x : ℝ}
    (hx : x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2) : D.pieceSum F x = F I x := by
  classical
  have hP1 : 1 ≤ D.bigP I.1 := le_trans (by exact_mod_cast hL) (D.bigP_ge hL I.1)
  obtain ⟨hx1, hx2⟩ := D.piece_bounds hL hI hx
  have hLx : (D.L : ℝ) ≤ x := (D.bigP_ge hL I.1).trans hx1
  have hs : D.scale x = I.1 := D.scale_eq hL hx1 hx2
  have huniq := mainLevels.exists_unique_retained hP1 ⟨hx1, hx2⟩
  unfold pieceSum
  rw [ite_eq_right (not_lt.mpr hLx), hs]
  rw [sum_eq_single (I.2.1, I.2.2)]
  · simp only [hx, ite_true]
  · intro b hb hne
    split_ifs with hxb
    · exfalso
      apply hne
      unfold retSet at hb
      rw [mem_filter] at hb
      exact huniq.unique ⟨hb.2, hxb⟩ ⟨hI, hx⟩
    · rfl
  · intro hnot
    exfalso
    apply hnot
    unfold retSet
    rw [mem_filter, mem_product, mem_range, mem_range]
    have hi : I.2.1 ≤ 7 := hI.1
    exact ⟨⟨by omega, (reached_lt hI.2.1).trans_le (count_le7 hP1 hi)⟩, hI⟩

end Data

theorem manyerror_sup {ε C1 C2 C3 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    ∃ P₀ : ℝ, 1 < P₀ ∧ ∀ D : Data, 3 ≤ D.d → P₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 →
      ∀ f : ℝ → ℂ, IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0) →
      AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) →
      ∀ I : Idx, D.Retained I → ∀ x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
        ‖D.E f x‖ ≤ errK C1 C2 C3 * geomS * D.X I ^ (-lam I.2.1 - 4 / 1000) * testNorm constructionVarpi f := by
  obtain ⟨P₀, hP₀, hgram⟩ := piece_gram
  refine ⟨P₀, hP₀, fun D hd hL hadm0 h f hf hfm I hI x hx => ?_⟩
  have hL1 : 1 ≤ D.L := by
    have : (1 : ℝ) ≤ D.L := hP₀.le.trans hL
    exact_mod_cast this
  set P := D.bigP I.1 with hPd
  have hPL : P₀ ≤ P := hL.trans (D.bigP_ge hL1 I.1)
  have hP1 : 1 ≤ P := hP₀.le.trans hPL
  have hP0 : 0 < P := by linarith
  have hi : I.2.1 ≤ 7 := hI.1
  have hj := reached_lt hI.2.1
  have hadm := mainLevels.admissible_of_reached hP1 (hadm0 I.1) I.2.1 I.2.2 hI.2.1
  obtain ⟨hdet, hinv, hcard⟩ := hgram P hPL I.2.1 I.2.2 hi hj hadm
  have hXP : P ≤ D.X I := mainLevels.left_ge hP0 _ _
  have hX : 1 < D.X I := by linarith
  have hH : 0 < D.H I := mainLevels.len_pos hP0 _
  have hHX : D.H I ≤ D.X I := (len_le_P hP0 _).trans hXP
  have hu1 : 0 ≤ 1 - mainLevels.u I.2.1 := by have := u_le I.2.1 hi; linarith
  have hHu : D.H I ≤ 2 * D.X I ^ (1 - mainLevels.u I.2.1) :=
    (len_le_two hP1 _).trans (by gcongr)
  have hx1 : x ≠ 1 := by have := hx.1; intro h1; rw [h1] at this; unfold Data.X at hX; linarith
  unfold Data.E
  rw [ite_eq_right hx1, D.pieceSum_eq hL1 _ hI hx]
  exact piece_err D hd hL1 h hC1 hC2 hC3 hε0 hε hI hi hX hH hHX hHu hdet hinv hcard hf hfm hx.1 hx.2

theorem pow_neg_le {M a : ℝ} (hM : 1 ≤ M) (ha : a ≤ -(1 / 1000)) : M ^ a ≤ M ^ (-(1 / 1000) : ℝ) :=
  rpow_le_rpow_of_exponent_le hM ha

theorem manyerror_one {d : ℕ} (hd : 3 ≤ d) {ε C1 C2 C3 : ℝ} (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Data, D.d = d → 1 ≤ D.L → ErrHyp D ε C1 C2 C3 →
      ∀ f : ℝ → ℂ, IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0) →
      AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) →
        ‖D.E f 1‖ ≤ K * testNorm constructionVarpi f := by
  obtain ⟨CR, hCR, hR⟩ := recR_bound hd
  have hWin := kapWindowBound_nonneg
  refine ⟨C3 * CR + (4 * kapWindowBound * C3 + C2) * geomS, ?_, fun D hdD hL h f hf hfm => ?_⟩
  · have : 0 ≤ geomS := tsum_nonneg fun j => by positivity
    positivity
  subst hdD
  have hT := testNorm_nonneg f
  have hd' : 3 ≤ D.d := hd
  have hA1 : ‖D.A 1‖ ≤ C3 := by
    have := h.short 0 1 1 (by norm_num) (by norm_num)
    simpa using this
  have hell : (1 : ℝ) ≤ constructionEll D.d := by
    unfold constructionEll
    have : (3 : ℝ) ≤ D.d := by exact_mod_cast hd'
    norm_num [constructionVarpi]; nlinarith
  have hLl : (D.L : ℝ) ^ (1 - constructionEll D.d) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by linarith)
  have hb : ∀ j : ℕ, ‖D.block 1 (2 ^ j) f 1‖ ≤
      (if j = 0 then C3 * CR * testNorm constructionVarpi f else 0) +
        (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) * testNorm constructionVarpi f := by
    intro j
    unfold Data.block
    rw [one_rpow, two_pow_cast]
    split_ifs with hs hj0 hj0
    · subst hj0
      unfold Data.blockSmall
      simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, sum_singleton, Nat.cast_one]
      rw [norm_neg, norm_mul]
      have hRb := hR D.L D.e hL D.w h.w_norm f hf 1 one_pos
      rw [one_rpow, mul_one] at hRb
      have h1 : ‖D.R f 1‖ ≤ CR * testNorm constructionVarpi f := by
        refine hRb.trans ?_
        calc CR * (D.L : ℝ) ^ (1 - constructionEll D.d) * testNorm constructionVarpi f
            ≤ CR * 1 * testNorm constructionVarpi f := by gcongr
          _ = _ := by ring
      have h2 := mul_le_mul hA1 h1 (norm_nonneg _) (by linarith)
      have h3 : 0 ≤ (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ 0) ^ (-(1 / 1000) : ℝ) * testNorm constructionVarpi f := by
        positivity
      linarith
    · exfalso
      have : (2 : ℝ) ≤ 2 ^ j := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hj0)
      linarith
    · subst hj0
      exfalso
      simp at hs
    · have hl := large_case D hd' hL h hC2 hC3 hε0 (X := 1) le_rfl j hf hfm (y := 1) le_rfl (by norm_num)
      refine hl.trans ?_
      simp only [one_rpow, one_mul, zero_add]
      have hM1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have e1 := pow_neg_le (a := ε + constructionVarpi - 1 / 100) hM1 (by norm_num [constructionVarpi]; linarith)
      have e2 := pow_neg_le (a := 1 / 2 + ε - constructionVarpi - 9751 / 5000) hM1
        (by norm_num [constructionVarpi]; linarith)
      have : 4 * kapWindowBound * C3 * ((2 : ℝ) ^ j) ^ (ε + constructionVarpi - 1 / 100) +
          C2 * ((2 : ℝ) ^ j) ^ (1 / 2 + ε - constructionVarpi - 9751 / 5000) ≤
          (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) := by
        have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 4 * kapWindowBound * C3)
        have := mul_le_mul_of_nonneg_left e2 hC2
        nlinarith
      exact mul_le_mul_of_nonneg_right this hT
  have hsum1 : Summable fun j : ℕ => (if j = 0 then C3 * CR * testNorm constructionVarpi f else 0) := by
    apply summable_of_ne_finset_zero (s := {0})
    intro j hj
    rw [Finset.mem_singleton] at hj
    rw [ite_eq_right hj]
  have hsum2 : Summable fun j : ℕ => (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) *
      testNorm constructionVarpi f := (geom_summable.mul_left _).mul_right _
  have hsum := hsum1.add hsum2
  have hns := Summable.of_norm_bounded hsum hb
  unfold Data.E
  rw [ite_eq_left rfl]
  refine (norm_tsum_le_tsum_norm hns.norm).trans ?_
  refine (hns.norm.tsum_le_tsum hb hsum).trans (le_of_eq ?_)
  rw [hsum1.tsum_add hsum2, tsum_ite_eq, tsum_mul_right, tsum_mul_left]
  unfold geomS
  ring

theorem piece_terms {ε C1 C2 C3 : ℝ} (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    ∃ P₀ : ℝ, 1 < P₀ ∧ ∀ D : Data, 3 ≤ D.d → P₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      ErrHyp D ε C1 C2 C3 →
      ∀ f : ℝ → ℂ, IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0) →
      AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) →
      ∀ I : Idx, D.Retained I → ∀ x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2, ∀ j : ℕ,
        ‖D.localErr (D.block (D.X I) (2 ^ j) f) I x‖ ≤
          errK C1 C2 C3 * (D.X I ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)) *
            testNorm constructionVarpi f := by
  obtain ⟨P₀, hP₀, hgram⟩ := piece_gram
  refine ⟨P₀, hP₀, fun D hd hL hadm0 h f hf hfm I hI x hx j => ?_⟩
  have hL1 : 1 ≤ D.L := by
    have : (1 : ℝ) ≤ D.L := hP₀.le.trans hL
    exact_mod_cast this
  set P := D.bigP I.1 with hPd
  have hPL : P₀ ≤ P := hL.trans (D.bigP_ge hL1 I.1)
  have hP1 : 1 ≤ P := hP₀.le.trans hPL
  have hP0 : 0 < P := by linarith
  have hi : I.2.1 ≤ 7 := hI.1
  have hj := reached_lt hI.2.1
  have hadm := mainLevels.admissible_of_reached hP1 (hadm0 I.1) I.2.1 I.2.2 hI.2.1
  obtain ⟨hdet, hinv, hcard⟩ := hgram P hPL I.2.1 I.2.2 hi hj hadm
  have hXP : P ≤ D.X I := mainLevels.left_ge hP0 _ _
  have hX : 1 < D.X I := by linarith
  have hH : 0 < D.H I := mainLevels.len_pos hP0 _
  have hHX : D.H I ≤ D.X I := (len_le_P hP0 _).trans hXP
  have hu1 : 0 ≤ 1 - mainLevels.u I.2.1 := by have := u_le I.2.1 hi; linarith
  have hHu : D.H I ≤ 2 * D.X I ^ (1 - mainLevels.u I.2.1) :=
    (len_le_two hP1 _).trans (by gcongr)
  exact term_bound D hd hL1 h hC1 hC2 hC3 hε0 hε hI hi hX hH hHX hHu hdet hinv hcard j hf hfm hx.1 hx.2

theorem one_terms {d : ℕ} (hd : 3 ≤ d) {ε C1 C2 C3 : ℝ} (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    ∃ CR : ℝ, 0 < CR ∧ ∀ D : Data, D.d = d → 1 ≤ D.L → ErrHyp D ε C1 C2 C3 →
      ∀ f : ℝ → ℂ, IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0) →
      AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) → ∀ j : ℕ,
        ‖D.block 1 (2 ^ j) f 1‖ ≤
          (if j = 0 then C3 * CR * testNorm constructionVarpi f else 0) +
            (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) * testNorm constructionVarpi f := by
  have hWin := kapWindowBound_nonneg
  obtain ⟨CR, hCR, hR⟩ := recR_bound hd
  refine ⟨CR, hCR, fun D hdD hL h f hf hfm j => ?_⟩
  subst hdD
  have hT := testNorm_nonneg f
  have hd' : 3 ≤ D.d := hd
  have hA1 : ‖D.A 1‖ ≤ C3 := by
    have := h.short 0 1 1 (by norm_num) (by norm_num)
    simpa using this
  have hell : (1 : ℝ) ≤ constructionEll D.d := by
    unfold constructionEll
    have : (3 : ℝ) ≤ D.d := by exact_mod_cast hd'
    norm_num [constructionVarpi]; nlinarith
  have hLl : (D.L : ℝ) ^ (1 - constructionEll D.d) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hL) (by linarith)
  unfold Data.block
  rw [one_rpow, two_pow_cast]
  split_ifs with hs hj0 hj0
  · subst hj0
    unfold Data.blockSmall
    simp only [pow_zero, mul_one, Nat.Ico_succ_singleton, sum_singleton, Nat.cast_one]
    rw [norm_neg, norm_mul]
    have hRb := hR D.L D.e hL D.w h.w_norm f hf 1 one_pos
    rw [one_rpow, mul_one] at hRb
    have h1 : ‖D.R f 1‖ ≤ CR * testNorm constructionVarpi f := by
      refine hRb.trans ?_
      calc CR * (D.L : ℝ) ^ (1 - constructionEll D.d) * testNorm constructionVarpi f
          ≤ CR * 1 * testNorm constructionVarpi f := by gcongr
        _ = _ := by ring
    have h2 := mul_le_mul hA1 h1 (norm_nonneg _) (by linarith)
    have h3 : 0 ≤ (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ 0) ^ (-(1 / 1000) : ℝ) * testNorm constructionVarpi f := by
      positivity
    linarith
  · exfalso
    have : (2 : ℝ) ≤ 2 ^ j := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.mpr hj0)
    linarith
  · subst hj0
    exfalso
    simp at hs
  · have hl := large_case D hd' hL h hC2 hC3 hε0 (X := 1) le_rfl j hf hfm (y := 1) le_rfl (by norm_num)
    refine hl.trans ?_
    simp only [one_rpow, one_mul, zero_add]
    have hM1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have e1 := pow_neg_le (a := ε + constructionVarpi - 1 / 100) hM1 (by norm_num [constructionVarpi]; linarith)
    have e2 := pow_neg_le (a := 1 / 2 + ε - constructionVarpi - 9751 / 5000) hM1
      (by norm_num [constructionVarpi]; linarith)
    have : 4 * kapWindowBound * C3 * ((2 : ℝ) ^ j) ^ (ε + constructionVarpi - 1 / 100) +
        C2 * ((2 : ℝ) ^ j) ^ (1 / 2 + ε - constructionVarpi - 9751 / 5000) ≤
        (4 * kapWindowBound * C3 + C2) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) := by
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 4 * kapWindowBound * C3)
      have := mul_le_mul_of_nonneg_left e2 hC2
      nlinarith
    exact mul_le_mul_of_nonneg_right this hT

end Selberg.Interpolation

module

public import SelbergOrthogonality.Interpolation.JAux

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory
open scoped Classical ENNReal

namespace Selberg.Interpolation

namespace Data

variable (D : Data)

theorem ind_lint (I : Idx) (z : Fin 2 → ℂ) (hX : 1 < D.X I) (hH : 0 < D.H I)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK) :
    ∫⁻ y, ‖(mainLevels.piece (D.bigP I.1) I.2.1 I.2.2).indicator
      (fun y => recover 2 (D.X I) (D.H I) z y) y‖ₑ ≤
      ENNReal.ofReal (4 * gramK * Real.log (D.X I) * ‖z‖) := by
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  simp_rw [enorm_indicator_eq_indicator_enorm]
  have hms : MeasurableSet (mainLevels.piece (D.bigP I.1) I.2.1 I.2.2) := measurableSet_Ico
  rw [lintegral_indicator hms]
  set B := Real.log (D.X I) / D.H I * (2 * (2 * (gramK * ‖z‖))) with hB
  have hpt : ∀ y ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
      ‖recover 2 (D.X I) (D.H I) z y‖ₑ ≤ ENNReal.ofReal B := by
    intro y hy
    rw [D.piece_eq] at hy
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    have := recover_norm_le 2 hX hH hK hinv z (fun r => norm_le_pi_norm z r) hy.1 hy.2
    push_cast at this
    exact this
  refine (setLIntegral_mono' measurableSet_Ico hpt).trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul
    (by rw [hB]; have := Real.log_nonneg hX.le; positivity)]
  congr 1
  rw [hB, show mainLevels.left (D.bigP I.1) I.2.1 I.2.2 + mainLevels.len (D.bigP I.1) I.2.1 -
    mainLevels.left (D.bigP I.1) I.2.1 I.2.2 = D.H I by unfold Data.H; ring]
  field_simp
  ring

theorem Jp_regionB (_hL : 1 ≤ D.L) (I : Idx) (z : Fin 2 → ℂ) {Cb η σ : ℝ}
    (hbg : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η) (hCb : 0 ≤ Cb) (hη0 : 0 < η)
    (hη1 : η ≤ 1) (hησ : η ≤ σ / 16) (hX : 1 < D.X I) (hH : 0 < D.H I) (hHX : D.H I ≤ D.X I)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK) :
    ∫⁻ x in Ici (D.X I ^ (1 / 4 : ℝ)), ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) ≤
      ENNReal.ofReal (8 * gramK * Cb / η * D.X I ^ (-(3 * σ / 16)) * Real.log (D.X I) * ‖z‖) := by
  set X := D.X I with hXd
  set H := D.H I with hHd
  set Y := X ^ (1 / 4 : ℝ) with hYd
  have hX0 : 0 < X := by linarith
  have hY1 : 1 ≤ Y := one_le_rpow hX.le (by norm_num)
  have hY0 : 0 < Y := by linarith
  have hσ0 : 0 ≤ σ := by linarith
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hX.le
  set ind := (mainLevels.piece (D.bigP I.1) I.2.1 I.2.2).indicator
    (fun y => recover 2 X H z y) with hind_d
  have hind : Measurable ind := (recover_cont _ _ z).measurable.indicator measurableSet_Ico
  have hmeas : ∀ m : ℕ, Measurable fun x : ℝ => ‖D.b m‖ₑ * ‖ind (m * x)‖ₑ := fun m =>
    ((hind.comp (measurable_const_mul (m : ℝ))).enorm).const_mul _
  set G : ℝ → ℝ≥0∞ := fun x => ∑' m : ℕ, ‖D.b m‖ₑ * ‖ind (m * x)‖ₑ with hGd
  have hG : Measurable G := Measurable.tsum hmeas
  have hpt : ∀ x ∈ Ici Y, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) ≤
      ENNReal.ofReal (Y ^ (-σ)) * G x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hY0 hx
    have h1 : x ^ (-σ) ≤ Y ^ (-σ) := rpow_le_rpow_of_nonpos hY0 hx (by linarith)
    calc ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ)) ≤ ENNReal.ofReal (‖D.Jp I z x‖ * Y ^ (-σ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
      _ = ENNReal.ofReal (Y ^ (-σ)) * ‖D.Jp I z x‖ₑ := by
          rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm]
      _ ≤ ENNReal.ofReal (Y ^ (-σ)) * G x := by
          gcongr
          rcases lt_or_ge x D.L with hxL | hxL
          · rw [D.Jp_low I z hxL, enorm_zero]
            exact zero_le
          · unfold Jp
            rw [ite_eq_right (not_lt.mpr hxL)]
            refine enorm_tsum_le_tsum_enorm.trans (le_of_eq ?_)
            simp only [enorm_mul]
            rfl
  set N := ⌊2 * X⌋₊ with hNd
  set K' := 4 * gramK * Real.log X * ‖z‖ with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set v : ℕ → ℝ := fun m => if m ∈ Finset.Icc 1 N then Cb * (m : ℝ) ^ (η - 1) * K' else 0 with hvd
  have hv0 : ∀ m, 0 ≤ v m := fun m => by
    simp only [hvd]
    split_ifs
    · positivity
    · exact le_rfl
  have hterm : ∀ m : ℕ, ∫⁻ x in Ici Y, ‖D.b m‖ₑ * ‖ind (m * x)‖ₑ ≤ ENNReal.ofReal (v m) := by
    intro m
    rw [lintegral_const_mul _ (show Measurable fun x : ℝ => ‖ind (m * x)‖ₑ from
      (hind.comp (measurable_const_mul (m : ℝ))).enorm)]
    by_cases hm0 : m = 0
    · subst hm0
      simp
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm1
    have hs := lint_scale (g := fun y => ‖ind y‖ₑ) hind.enorm hmr Y
    rw [hs]
    by_cases hmN : m ≤ N
    · have hmem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
      have hv : v m = Cb * (m : ℝ) ^ (η - 1) * K' := by simp only [hvd]; rw [ite_eq_left hmem]
      rw [hv]
      have hI1 : ∫⁻ y in Ici ((m : ℝ) * Y), ‖ind y‖ₑ ≤ ENNReal.ofReal K' :=
        (setLIntegral_le_lintegral _ _).trans (D.ind_lint I z hX hH hinv)
      have hbm : ‖D.b m‖ₑ ≤ ENNReal.ofReal (Cb * (m : ℝ) ^ η) := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hbg m hm1)
      calc ‖D.b m‖ₑ * (ENNReal.ofReal (1 / m) * ∫⁻ y in Ici ((m : ℝ) * Y), ‖ind y‖ₑ)
          ≤ ENNReal.ofReal (Cb * (m : ℝ) ^ η) * (ENNReal.ofReal (1 / m) * ENNReal.ofReal K') := by
            gcongr
        _ = ENNReal.ofReal (Cb * (m : ℝ) ^ η * (1 / m * K')) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (Cb * (m : ℝ) ^ (η - 1) * K') := by
            congr 1
            rw [rpow_sub_one hmr.ne']
            ring
    · have hm2 : 2 * X < m := (Nat.floor_lt (by linarith)).mp (by omega)
      have hzero : ∫⁻ y in Ici ((m : ℝ) * Y), ‖ind y‖ₑ = 0 := by
        refine le_antisymm ?_ zero_le
        refine (setLIntegral_mono' measurableSet_Ici fun y hy => ?_).trans (le_of_eq (lintegral_zero))
        have hy' : (m : ℝ) ≤ y := le_trans (le_mul_of_one_le_right hmr.le hY1) hy
        have hn : y ∉ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2 := by
          rw [D.piece_eq]
          intro h
          have := h.2
          linarith
        simp only [hind_d]
        rw [Set.indicator_of_notMem hn, enorm_zero]
      rw [hzero, mul_zero, mul_zero]
      exact zero_le
  have hsum : ∑' m : ℕ, ENNReal.ofReal (v m) = ENNReal.ofReal (∑ m ∈ Finset.Icc 1 N, v m) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N)]
    · exact (ENNReal.ofReal_sum_of_nonneg fun m _ => hv0 m).symm
    · intro m hm
      simp only [hvd]
      rw [ite_eq_right hm, ENNReal.ofReal_zero]
  have hsumle : ∑ m ∈ Finset.Icc 1 N, v m ≤ Cb * K' * (2 * X ^ η / η) := by
    have e : ∑ m ∈ Finset.Icc 1 N, v m = Cb * K' * ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (η - 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm => ?_
      simp only [hvd]
      rw [ite_eq_left hm]
      ring
    rw [e]
    have h1 := sum_rpow_le hη0 hη1 N
    have hN : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    have h2 : (N : ℝ) ^ η ≤ (2 * X) ^ η := rpow_le_rpow (Nat.cast_nonneg _) hN hη0.le
    have h3 : (2 * X) ^ η ≤ 2 * X ^ η := by
      rw [mul_rpow (by norm_num) hX0.le]
      have : (2 : ℝ) ^ η ≤ 2 := by
        calc (2 : ℝ) ^ η ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hη1
          _ = 2 := rpow_one 2
      exact mul_le_mul_of_nonneg_right this (rpow_nonneg hX0.le _)
    have h4 : ∑ m ∈ Finset.Icc 1 N, (m : ℝ) ^ (η - 1) ≤ 2 * X ^ η / η :=
      h1.trans (div_le_div_of_nonneg_right (h2.trans h3) hη0.le)
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  have hYσ : Y ^ (-σ) = X ^ (-(σ / 4)) := by
    rw [hYd, ← rpow_mul hX0.le]
    ring_nf
  calc ∫⁻ x in Ici Y, ENNReal.ofReal (‖D.Jp I z x‖ * x ^ (-σ))
      ≤ ∫⁻ x in Ici Y, ENNReal.ofReal (Y ^ (-σ)) * G x := setLIntegral_mono' measurableSet_Ici hpt
    _ = ENNReal.ofReal (Y ^ (-σ)) * ∫⁻ x in Ici Y, G x := lintegral_const_mul _ hG
    _ = ENNReal.ofReal (Y ^ (-σ)) * ∑' m : ℕ, ∫⁻ x in Ici Y, ‖D.b m‖ₑ * ‖ind (m * x)‖ₑ := by
        rw [lintegral_tsum fun m => (hmeas m).aemeasurable]
    _ ≤ ENNReal.ofReal (Y ^ (-σ)) * ∑' m : ℕ, ENNReal.ofReal (v m) := by
        gcongr with m
        exact hterm m
    _ = ENNReal.ofReal (Y ^ (-σ) * ∑ m ∈ Finset.Icc 1 N, v m) := by
        rw [hsum, ← ENNReal.ofReal_mul (rpow_nonneg hY0.le _)]
    _ ≤ ENNReal.ofReal (8 * gramK * Cb / η * X ^ (-(3 * σ / 16)) * Real.log X * ‖z‖) := by
        apply ENNReal.ofReal_le_ofReal
        rw [hYσ]
        have hpow : X ^ (-(σ / 4)) * X ^ η ≤ X ^ (-(3 * σ / 16)) := by
          rw [← rpow_add hX0]
          exact rpow_le_rpow_of_exponent_le hX.le (by linarith)
        have hXs : 0 ≤ X ^ (-(σ / 4)) := rpow_nonneg hX0.le _
        calc X ^ (-(σ / 4)) * ∑ m ∈ Finset.Icc 1 N, v m ≤ X ^ (-(σ / 4)) * (Cb * K' * (2 * X ^ η / η)) :=
              mul_le_mul_of_nonneg_left hsumle hXs
          _ = 8 * gramK * Cb / η * (X ^ (-(σ / 4)) * X ^ η) * Real.log X * ‖z‖ := by
              rw [hK']; field_simp; ring
          _ ≤ 8 * gramK * Cb / η * X ^ (-(3 * σ / 16)) * Real.log X * ‖z‖ := by
              have : 0 ≤ 8 * gramK * Cb / η := by positivity
              have h5 := mul_le_mul_of_nonneg_left hpow this
              have h6 : 0 ≤ Real.log X * ‖z‖ := by positivity
              nlinarith

end Data

end Selberg.Interpolation

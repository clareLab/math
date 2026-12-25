module

public import SelbergDefinitions.Interpolation.ManyError
public import SelbergOrthogonality.Interpolation.LargeBlock
public import SelbergOrthogonality.Interpolation.Exponents

@[expose] public section

noncomputable section

open Finset Real MeasureTheory
open scoped ComplexConjugate

namespace Selberg.Interpolation

theorem testNorm_nonneg (f : ℝ → ℂ) : 0 ≤ testNorm constructionVarpi f :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : (0 : ℝ) < t := ht
    positivity

theorem two_pow_cast (j : ℕ) : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl

theorem small_case (D : Data) {ε C1 C2 C3 : ℝ} (hd : 3 ≤ D.d) (hL : 1 ≤ D.L)
    (h : ErrHyp D ε C1 C2 C3) (hC1 : 0 ≤ C1) {I : Idx} (hI : D.Retained I) {u : ℝ}
    (hX : 1 < D.X I) (hH : 0 < D.H I) (hHu : D.H I ≤ 2 * D.X I ^ (1 - u))
    (hdet : IsUnit (gram 2 (D.X I) (D.H I)).det)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK)
    (hcard : ((primesIn (D.X I) (D.H I)).card : ℝ) ≤ 17 * D.H I / Real.log (D.X I))
    (j : ℕ) {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {x : ℝ} (hx₀ : D.X I ≤ x)
    (hx₁ : x < D.X I + D.H I) :
    ‖D.localErr (D.blockSmall (2 ^ j) f) I x‖ ≤ (1 + 68 * gramK) *
      (4 * C1 * (D.X I ^ (ε - constructionVarpi - 199 / 100 * u) * ((2 : ℝ) ^ j) ^ (ε + 1 / 2 - constructionVarpi))) *
        testNorm constructionVarpi f := by
  set X := D.X I with hXd
  set H := D.H I with hHd
  have hX0 : 0 < X := by linarith
  have hM1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  set G := C1 * ((2 : ℝ) ^ j * X) ^ ε * √((2 : ℝ) ^ j) * ((2 : ℝ) ^ j * X) ^ (-constructionVarpi) *
    (H / X) ^ (199 / 100 : ℝ) with hG
  have hG0 : 0 ≤ G := by positivity
  have hks : ∀ t y : ℝ, 0 < t → y ∈ Set.Icc X (X + H) →
      ‖∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), D.A m *
        secK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) X H t y m‖ ≤ G * t ^ (-constructionVarpi) := by
    intro t y ht hy
    refine (h.ks1 I hI j t y ht hy).trans (le_of_eq ?_)
    rw [hG, mul_rpow (by positivity) ht.le]
    ring
  have hsec := fun y (hy : y ∈ Set.Icc X (X + H)) =>
    small_block_secant hd hL D.e D.w h.w_norm D.A (M := 2 ^ j) (by positivity) hf hfm hX0 hH hG0 hks hy
  have hloc := local_err_bound hX hH (by have := testNorm_nonneg f; positivity) hdet hinv hcard
    (D.blockSmall (2 ^ j) f) (fun y hy₀ hy₁ => hsec y ⟨hy₀, hy₁.le⟩) hx₀ hx₁
  have hcoef := small_coef (M := (2 : ℝ) ^ j) (ϖ := constructionVarpi) (ε := ε) hC1 hX.le hM1 hH hHu
  unfold Data.localErr Data.mom
  have hK : (0 : ℝ) ≤ 1 + 68 * gramK := by unfold gramK; norm_num
  refine hloc.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcoef (testNorm_nonneg f)) hK) ?_)
  ring

theorem large_case (D : Data) {ε C1 C2 C3 : ℝ} (hd : 3 ≤ D.d) (hL : 1 ≤ D.L)
    (h : ErrHyp D ε C1 C2 C3) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hε : 0 ≤ ε) {X : ℝ} (hX : 1 ≤ X)
    (j : ℕ) {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {y : ℝ} (hy : X ≤ y)
    (hy2 : y ≤ 2 * X) :
    ‖D.blockLarge (2 ^ j) f y‖ ≤
      (4 * kapWindowBound * C3 * (X ^ (constructionVarpi - 1) * ((2 : ℝ) ^ j) ^ (ε + constructionVarpi - 1 / 100)) +
        C2 * (X ^ (-constructionVarpi) * ((2 : ℝ) ^ j) ^ (1 / 2 + ε - constructionVarpi - 9751 / 5000))) *
        testNorm constructionVarpi f := by
  have hy0 : 0 < y := by linarith
  have hv0 : (0 : ℝ) ≤ constructionVarpi := by norm_num [constructionVarpi]
  have hM : 0 < 2 ^ j := by positivity
  have hMc := two_pow_cast j
  have hM1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  obtain ⟨hB1, hBM⟩ := blockB_bounds (2 ^ j) hM
  set B := blockB (2 ^ j) with hBd
  have hBeq : B = ((2 : ℝ) ^ j) ^ (1 / 50 : ℝ) := by rw [hBd, blockB, hMc]
  set Q := C3 * ((2 : ℝ) ^ j) ^ ε * √(B + 1) with hQ
  have hS : ∀ a k : ℕ, 2 ^ j ≤ a → a + k ≤ 2 * 2 ^ j → (k : ℝ) ≤ B + 1 →
      ‖∑ m ∈ Ico a (a + k), D.A m‖ ≤ Q := by
    intro a k ha hak hk
    refine (h.short j a k ha hak).trans ?_
    rw [hQ, mul_assoc]
    gcongr
  have h1 := large_first D.A hM hB1 hBM (by positivity) hS hf hfm hy0
  set G2 := C2 * ((2 : ℝ) ^ j) ^ (1 / 2 + ε) * ((2 : ℝ) ^ j * y) ^ (-constructionVarpi) *
    (B / 2 ^ j) ^ (199 / 100 : ℝ) with hG2
  have hks : ∀ t : ℝ, 0 < t →
      ‖∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), D.A m *
        delK (fun v => ((recKernel D.d D.L D.e v : ℝ) : ℂ)) B (y * t) m‖ ≤ G2 * t ^ (-constructionVarpi) := by
    intro t ht
    refine (h.ks2 j (y * t) (by positivity)).trans (le_of_eq ?_)
    rw [hG2, ← mul_assoc, mul_rpow (by positivity) ht.le]
    ring
  have h2 := large_second hd hL D.e D.w h.w_norm D.A hM (by linarith) hf hfm hy0 hks
  have hsplit : D.blockLarge (2 ^ j) f y =
      ∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), D.A m *
        ((∫ t in Set.Ioi 0, (kap ((t / y - m) / B) : ℂ) * f t) / (B * y)) +
      ∑ m ∈ Ico (2 ^ j) (2 * 2 ^ j), D.A m *
        ((∫ z in Set.Icc (0 : ℝ) 1, (kap z : ℂ) * recR D.d D.L D.e D.w f ((m + B * z) * y)) -
          recR D.d D.L D.e D.w f (m * y)) := by
    rw [← sum_add_distrib]
    unfold Data.blockLarge Data.R
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have hc1 := large_coef1 (C3 := C3) (ε := ε) (ϖ := constructionVarpi) (M := (2 : ℝ) ^ j) hC3 hε hv0
    (by norm_num [constructionVarpi]) hX hM1 hy hy2
  have hc2 := large_coef2 (C2 := C2) (ε := ε) (ϖ := constructionVarpi) (M := (2 : ℝ) ^ j) (y := y) hC2 hv0
    hX hM1 hy
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add (h1.trans ?_) (h2.trans ?_)
  · refine mul_le_mul_of_nonneg_right ?_ (testNorm_nonneg f)
    rw [hMc, hQ, hBeq]
    exact hc1
  · refine mul_le_mul_of_nonneg_right ?_ (testNorm_nonneg f)
    rw [hG2, hBeq]
    exact hc2

theorem lam_le_one {i : ℕ} (hi : i ≤ 7) : lam i ≤ 1 := by
  unfold lam
  split_ifs with h
  · have := u_le i hi; linarith
  · exact le_rfl

theorem exp_small {i : ℕ} (hi : i ≤ 7) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    (ε - constructionVarpi - 199 / 100 * mainLevels.u i) + 18 / 25 * ((ε + 1 / 2 - constructionVarpi) + 1 / 1000) ≤
      -lam i - 4 / 1000 := by
  have hu : mainLevels.u i = 49 / 100 + 3 / 100 * (i : ℝ) := rfl
  have hi' : (i : ℝ) ≤ 7 := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold lam
  rw [hu]
  split_ifs with h
  · norm_num [constructionVarpi]; nlinarith
  · have : i = 7 := by omega
    subst this
    norm_num [constructionVarpi]; linarith

theorem exp_large1 {i : ℕ} (hi : i ≤ 7) {ε : ℝ} (hε : ε ≤ 1 / 200000) :
    (constructionVarpi - 1) + 18 / 25 * ((ε + constructionVarpi - 1 / 100) + 1 / 1000) ≤ -lam i - 4 / 1000 := by
  have := lam_le_one hi
  norm_num [constructionVarpi]; linarith

theorem exp_large2 {i : ℕ} (hi : i ≤ 7) {ε : ℝ} (hε : ε ≤ 1 / 200000) :
    (-constructionVarpi) + 18 / 25 * ((1 / 2 + ε - constructionVarpi - 9751 / 5000) + 1 / 1000) ≤ -lam i - 4 / 1000 := by
  have := lam_le_one hi
  norm_num [constructionVarpi]; linarith

def errK (C1 C2 C3 : ℝ) : ℝ := (1 + 68 * gramK) * (4 * C1 + 4 * kapWindowBound * C3 + C2)

theorem term_bound (D : Data) {ε C1 C2 C3 : ℝ} (hd : 3 ≤ D.d) (hL : 1 ≤ D.L)
    (h : ErrHyp D ε C1 C2 C3) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 200000) {I : Idx} (hI : D.Retained I) (hi : I.2.1 ≤ 7)
    (hX : 1 < D.X I) (hH : 0 < D.H I) (hHX : D.H I ≤ D.X I)
    (hHu : D.H I ≤ 2 * D.X I ^ (1 - mainLevels.u I.2.1))
    (hdet : IsUnit (gram 2 (D.X I) (D.H I)).det)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK)
    (hcard : ((primesIn (D.X I) (D.H I)).card : ℝ) ≤ 17 * D.H I / Real.log (D.X I))
    (j : ℕ) {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {x : ℝ} (hx₀ : D.X I ≤ x)
    (hx₁ : x < D.X I + D.H I) :
    ‖D.localErr (D.block (D.X I) (2 ^ j) f) I x‖ ≤
      errK C1 C2 C3 * (D.X I ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)) *
        testNorm constructionVarpi f := by
  have hWin := kapWindowBound_nonneg
  set X := D.X I with hXd
  have hM1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hK : (0 : ℝ) ≤ 1 + 68 * gramK := by unfold gramK; norm_num
  have hT := testNorm_nonneg f
  have hP : 0 ≤ X ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) := by positivity
  unfold Data.block
  split_ifs with hs
  · rw [two_pow_cast] at hs
    have h1 := small_case D hd hL h hC1 hI hX hH hHu hdet hinv hcard j hf hfm hx₀ hx₁
    have h2 := pow_small (δ := 1 / 1000) hX.le hM1 hs (by norm_num [constructionVarpi]; linarith)
      (exp_small hi hε0 hε)
    refine h1.trans ?_
    unfold errK
    have h3 : 4 * C1 * (X ^ (ε - constructionVarpi - 199 / 100 * mainLevels.u I.2.1) *
        ((2 : ℝ) ^ j) ^ (ε + 1 / 2 - constructionVarpi)) ≤
        (4 * C1 + 4 * kapWindowBound * C3 + C2) * (X ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)) :=
      mul_le_mul (by nlinarith [mul_nonneg hWin hC3]) h2 (by positivity) (by positivity)
    calc (1 + 68 * gramK) * (4 * C1 * (X ^ (ε - constructionVarpi - 199 / 100 * mainLevels.u I.2.1) *
          ((2 : ℝ) ^ j) ^ (ε + 1 / 2 - constructionVarpi))) * testNorm constructionVarpi f
        ≤ (1 + 68 * gramK) * ((4 * C1 + 4 * kapWindowBound * C3 + C2) *
          (X ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ))) * testNorm constructionVarpi f := by
          gcongr
      _ = _ := by ring
  · rw [two_pow_cast] at hs
    push Not at hs
    have hb1 := pow_large (δ := 1 / 1000) (a := constructionVarpi - 1) hX.le hs
      (by norm_num [constructionVarpi]; linarith) (exp_large1 hi hε)
    have hb2 := pow_large (δ := 1 / 1000) (a := -constructionVarpi) hX.le hs
      (by norm_num [constructionVarpi]; linarith) (exp_large2 hi hε)
    have hG : 0 ≤ (4 * kapWindowBound * C3 * (X ^ (constructionVarpi - 1) * ((2 : ℝ) ^ j) ^ (ε + constructionVarpi - 1 / 100)) +
        C2 * (X ^ (-constructionVarpi) * ((2 : ℝ) ^ j) ^ (1 / 2 + ε - constructionVarpi - 9751 / 5000))) *
          testNorm constructionVarpi f := by positivity
    have hloc := local_err_bound' hX hH hG hinv hcard (D.blockLarge (2 ^ j) f)
      (fun y hy₀ hy₁ => large_case D hd hL h hC2 hC3 hε0 hX.le j hf hfm hy₀ (by linarith)) hx₀ hx₁
    unfold Data.localErr Data.mom
    refine hloc.trans ?_
    unfold errK
    have h3 : 4 * kapWindowBound * C3 * (X ^ (constructionVarpi - 1) * ((2 : ℝ) ^ j) ^ (ε + constructionVarpi - 1 / 100)) +
        C2 * (X ^ (-constructionVarpi) * ((2 : ℝ) ^ j) ^ (1 / 2 + ε - constructionVarpi - 9751 / 5000)) ≤
        (4 * C1 + 4 * kapWindowBound * C3 + C2) * (X ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)) := by
      have e1 := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ 4 * kapWindowBound * C3)
      have e2 := mul_le_mul_of_nonneg_left hb2 hC2
      nlinarith
    calc (1 + 68 * gramK) * ((4 * kapWindowBound * C3 * (X ^ (constructionVarpi - 1) * ((2 : ℝ) ^ j) ^ (ε + constructionVarpi - 1 / 100)) +
          C2 * (X ^ (-constructionVarpi) * ((2 : ℝ) ^ j) ^ (1 / 2 + ε - constructionVarpi - 9751 / 5000))) *
            testNorm constructionVarpi f)
        ≤ (1 + 68 * gramK) * ((4 * C1 + 4 * kapWindowBound * C3 + C2) *
          (X ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)) * testNorm constructionVarpi f) := by
          gcongr
      _ = _ := by ring

def geomS : ℝ := ∑' j : ℕ, ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)

theorem geom_summable : Summable fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ) := by
  have e : (fun j : ℕ => ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)) =
      fun j : ℕ => ((2 : ℝ) ^ (-(1 / 1000) : ℝ)) ^ j := by
    funext j
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_mul (by norm_num), mul_comm]
  rw [e]
  refine summable_geometric_of_lt_one (by positivity) ?_
  exact rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem piece_err (D : Data) {ε C1 C2 C3 : ℝ} (hd : 3 ≤ D.d) (hL : 1 ≤ D.L)
    (h : ErrHyp D ε C1 C2 C3) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / 200000) {I : Idx} (hI : D.Retained I) (hi : I.2.1 ≤ 7)
    (hX : 1 < D.X I) (hH : 0 < D.H I) (hHX : D.H I ≤ D.X I)
    (hHu : D.H I ≤ 2 * D.X I ^ (1 - mainLevels.u I.2.1))
    (hdet : IsUnit (gram 2 (D.X I) (D.H I)).det)
    (hinv : ∀ r r', |(gram 2 (D.X I) (D.H I))⁻¹ r r'| ≤ gramK)
    (hcard : ((primesIn (D.X I) (D.H I)).card : ℝ) ≤ 17 * D.H I / Real.log (D.X I))
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t => ‖f t‖ * t ^ (-constructionVarpi)) (Set.Ioi 0))
    (hfm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0))) {x : ℝ} (hx₀ : D.X I ≤ x)
    (hx₁ : x < D.X I + D.H I) :
    ‖∑' j : ℕ, D.localErr (D.block (D.X I) (2 ^ j) f) I x‖ ≤
      errK C1 C2 C3 * geomS * D.X I ^ (-lam I.2.1 - 4 / 1000) * testNorm constructionVarpi f := by
  have hb := fun j => term_bound D hd hL h hC1 hC2 hC3 hε0 hε hI hi hX hH hHX hHu hdet hinv hcard j
    hf hfm hx₀ hx₁
  have hsum : Summable fun j : ℕ => errK C1 C2 C3 *
      (D.X I ^ (-lam I.2.1 - 4 / 1000) * ((2 : ℝ) ^ j) ^ (-(1 / 1000) : ℝ)) * testNorm constructionVarpi f :=
    ((geom_summable.mul_left (D.X I ^ (-lam I.2.1 - 4 / 1000))).mul_left (errK C1 C2 C3)).mul_right _
  have hns := Summable.of_norm_bounded hsum hb
  refine (norm_tsum_le_tsum_norm hns.norm).trans ?_
  refine (hns.norm.tsum_le_tsum hb hsum).trans (le_of_eq ?_)
  rw [tsum_mul_right, tsum_mul_left, tsum_mul_left]
  unfold geomS
  ring

end Selberg.Interpolation

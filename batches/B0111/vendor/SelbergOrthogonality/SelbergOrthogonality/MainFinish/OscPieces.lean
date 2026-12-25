module

public import SelbergOrthogonality.MainFinish.OscTaylor
public import SelbergOrthogonality.Interpolation.ManyErrorMain

@[expose] public section

noncomputable section

open Finset Real

namespace Selberg.MainFinish

open Selberg.Interpolation

theorem zx_large {Z X a b : ℝ} (hZ : 1 ≤ Z) (hb : b ≤ 0) (hXZ : Z ^ (7 / 8 : ℝ) ≤ X)
    (hab : a + 7 / 8 * b ≤ 0) : Z ^ a * X ^ b ≤ 1 := by
  have hZ0 : 0 < Z := by linarith
  have h1 : X ^ b ≤ (Z ^ (7 / 8 : ℝ)) ^ b := rpow_le_rpow_of_nonpos (rpow_pos_of_pos hZ0 _) hXZ hb
  rw [← rpow_mul hZ0.le] at h1
  calc Z ^ a * X ^ b ≤ Z ^ a * Z ^ (7 / 8 * b) := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hZ0.le _)
    _ = Z ^ (a + 7 / 8 * b) := (rpow_add hZ0 _ _).symm
    _ ≤ Z ^ (0 : ℝ) := rpow_le_rpow_of_exponent_le hZ hab
    _ = 1 := rpow_zero _

theorem zx_small {Z X a b c : ℝ} (hZ : 1 ≤ Z) (hX : 0 ≤ X) (hb : 0 ≤ b)
    (hXZ : X ≤ Z ^ (7 / 8 : ℝ)) (hab : a + 7 / 8 * b ≤ c) : Z ^ a * X ^ b ≤ Z ^ c := by
  have hZ0 : 0 < Z := by linarith
  have h1 : X ^ b ≤ (Z ^ (7 / 8 : ℝ)) ^ b := rpow_le_rpow hX hXZ hb
  rw [← rpow_mul hZ0.le] at h1
  calc Z ^ a * X ^ b ≤ Z ^ a * Z ^ (7 / 8 * b) := mul_le_mul_of_nonneg_left h1 (rpow_nonneg hZ0.le _)
    _ = Z ^ (a + 7 / 8 * b) := (rpow_add hZ0 _ _).symm
    _ ≤ Z ^ c := rpow_le_rpow_of_exponent_le hZ hab

theorem small_exponent {Z X s : ℝ} (hZ : 1 ≤ Z) (hX : 0 < X) (hXZ : X ≤ Z ^ (7 / 8 : ℝ))
    (hs : s ≤ 1 / 2 + 1 / 200000) :
    (2 * Z / X) ^ s ≤ 2 * Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ) := by
  have hZ0 : 0 < Z := by linarith
  have h2 : (2 : ℝ) ^ s ≤ 2 := by
    calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hkey := zx_small (a := s) (b := 1 + 1 / 250 - s) (c := 1 - 1 / 1000) hZ hX.le (by linarith)
    hXZ (by linarith)
  have hsplit : X ^ (-s) = X ^ (1 + 1 / 250 - s) * X ^ (-(1 + 1 / 250) : ℝ) := by
    rw [← rpow_add hX]
    congr 1
    ring
  calc (2 * Z / X) ^ s = 2 ^ s * (Z ^ s * X ^ (-s)) := by
        rw [div_rpow (by positivity) hX.le, mul_rpow (by norm_num) hZ0.le, rpow_neg hX.le]
        ring
    _ = 2 ^ s * ((Z ^ s * X ^ (1 + 1 / 250 - s)) * X ^ (-(1 + 1 / 250) : ℝ)) := by
        rw [hsplit]
        ring
    _ ≤ 2 * (Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ)) := by
        gcongr
    _ = 2 * Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ) := by ring

theorem large_exponent {Z X H u q ε : ℝ} (hZ : 1 ≤ Z) (hX : 1 ≤ X) (hXZ : Z ^ (7 / 8 : ℝ) ≤ X)
    (hH0 : 0 ≤ H) (hHu : H ≤ 2 * X ^ (1 - u)) (hu : 49 / 100 ≤ u)
    (hq : q ≤ 2 / 5) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000) :
    (Z ^ (q - 1)) ^ 2 * (2 * Z / X) ^ 3 * (2 * Z / X) ^ ε * H ^ 2 ≤
      64 * Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ) := by
  have hZ0 : 0 < Z := by linarith
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 ≤ 2 * Z / X := by positivity
  have hQ : 2 * Z / X ≤ 2 * Z := div_le_self (by positivity) hX
  have hε2 : (2 * Z / X) ^ ε ≤ 2 * Z ^ ε := by
    calc (2 * Z / X) ^ ε ≤ (2 * Z) ^ ε := rpow_le_rpow hQ0 hQ hε0
      _ = 2 ^ ε * Z ^ ε := mul_rpow (by norm_num) hZ0.le
      _ ≤ 2 * Z ^ ε := by
        gcongr
        calc (2 : ℝ) ^ ε ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := rpow_one 2
  have hX2 : (X ^ (1 - u)) ^ 2 = X ^ (2 - 2 * u) := by
    rw [← rpow_natCast, ← rpow_mul hX0.le]
    congr 1
    push_cast
    ring
  have hH2 : H ^ 2 ≤ 4 * X ^ (2 - 2 * u) := by
    calc H ^ 2 ≤ (2 * X ^ (1 - u)) ^ 2 := pow_le_pow_left₀ hH0 hHu 2
      _ = 4 * X ^ (2 - 2 * u) := by rw [mul_pow, hX2]; norm_num
  have hZq : (Z ^ (q - 1)) ^ 2 = Z ^ (2 * q - 2) := by
    rw [← rpow_natCast, ← rpow_mul hZ0.le]
    congr 1
    push_cast
    ring
  have hZ3 : Z ^ 3 = Z ^ (3 : ℝ) := by rw [← rpow_natCast]; norm_num
  have hX3 : X ^ 3 = X ^ (3 : ℝ) := by rw [← rpow_natCast]; norm_num
  have hQ3 : (2 * Z / X) ^ 3 = 8 * Z ^ (3 : ℝ) / X ^ (3 : ℝ) := by
    rw [← hZ3, ← hX3]
    ring
  have hZc : Z ^ (2 * q - 2) * Z ^ (3 : ℝ) * Z ^ ε =
      Z ^ (1 - 1 / 1000 : ℝ) * Z ^ (2 * q + ε + 1 / 1000) := by
    rw [← rpow_add hZ0, ← rpow_add hZ0, ← rpow_add hZ0]
    congr 1
    ring
  have hXc : X ^ (2 - 2 * u) / X ^ (3 : ℝ) =
      X ^ (-(1 + 1 / 250) : ℝ) * X ^ (1 / 250 - 2 * u) := by
    rw [← rpow_sub hX0, ← rpow_add hX0]
    congr 1
    ring
  have hbr := zx_large (a := 2 * q + ε + 1 / 1000) (b := 1 / 250 - 2 * u) hZ (by linarith) hXZ
    (by linarith)
  have hP1 : 0 ≤ Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ) := by positivity
  calc (Z ^ (q - 1)) ^ 2 * (2 * Z / X) ^ 3 * (2 * Z / X) ^ ε * H ^ 2
      ≤ Z ^ (2 * q - 2) * (8 * Z ^ (3 : ℝ) / X ^ (3 : ℝ)) * (2 * Z ^ ε) * (4 * X ^ (2 - 2 * u)) := by
        rw [hZq, hQ3]
        gcongr
    _ = 64 * (Z ^ (2 * q - 2) * Z ^ (3 : ℝ) * Z ^ ε) * (X ^ (2 - 2 * u) / X ^ (3 : ℝ)) := by ring
    _ = 64 * (Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ)) *
          (Z ^ (2 * q + ε + 1 / 1000) * X ^ (1 / 250 - 2 * u)) := by
        rw [hZc, hXc]
        ring
    _ ≤ 64 * (Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ)) * 1 := by
        gcongr
    _ = 64 * Z ^ (1 - 1 / 1000 : ℝ) * X ^ (-(1 + 1 / 250) : ℝ) := by ring

theorem tenth_root {d : ℕ} {Z : ℝ} (hZ : (512 * (d : ℝ)) ^ 10 ≤ Z) :
    512 * (d : ℝ) ≤ Z ^ (1 / 10 : ℝ) := by
  have h0 : (0 : ℝ) ≤ 512 * d := by positivity
  calc 512 * (d : ℝ) = ((512 * (d : ℝ)) ^ 10) ^ (1 / 10 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul h0]
        norm_num
    _ ≤ Z ^ (1 / 10 : ℝ) := rpow_le_rpow (by positivity) hZ (by norm_num)

theorem v_small {d : ℕ} (hd : 5 ≤ d) {Z y M : ℝ} (hZ : (512 * (d : ℝ)) ^ 10 ≤ Z) (hy : 0 < y)
    (hy2 : y ≤ 2 * Z ^ (7 / 8 : ℝ)) (h1 : Z < 2 * M * y) (h2 : M * y < 2 * Z) :
    (d : ℝ) * (M * y) ^ (2 / (d : ℝ)) ≤ M ^ 4 := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hZ1 : 1 ≤ Z := le_trans (one_le_pow₀ (by linarith)) hZ
  have hZ0 : 0 < Z := by linarith
  have hM0 : 0 < M := by
    by_contra h
    push Not at h
    nlinarith
  have hroot := tenth_root hZ
  have hZ78 : 0 < Z ^ (7 / 8 : ℝ) := rpow_pos_of_pos hZ0 _
  have hMlow : Z ^ (1 / 8 : ℝ) / 4 ≤ M := by
    have h3 : Z ≤ 2 * M * (2 * Z ^ (7 / 8 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hy2 (by positivity : (0 : ℝ) ≤ 2 * M)
      linarith
    have h4 : Z = Z ^ (1 / 8 : ℝ) * Z ^ (7 / 8 : ℝ) := by
      rw [← rpow_add hZ0]
      norm_num
    rw [div_le_iff₀ (by norm_num)]
    rw [h4] at h3
    nlinarith
  have hM4 : Z ^ (1 / 2 : ℝ) / 256 ≤ M ^ 4 := by
    have h5 : (Z ^ (1 / 8 : ℝ) / 4) ^ 4 ≤ M ^ 4 :=
      pow_le_pow_left₀ (by positivity) hMlow 4
    have h6 : (Z ^ (1 / 8 : ℝ) / 4) ^ 4 = Z ^ (1 / 2 : ℝ) / 256 := by
      rw [div_pow, ← rpow_natCast, ← rpow_mul hZ0.le]
      norm_num
    linarith
  have hq : 2 / (d : ℝ) ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd5
  have hMy : (M * y) ^ (2 / (d : ℝ)) ≤ 2 * Z ^ (2 / 5 : ℝ) := by
    calc (M * y) ^ (2 / (d : ℝ)) ≤ (2 * Z) ^ (2 / (d : ℝ)) :=
          rpow_le_rpow (by positivity) h2.le (by positivity)
      _ ≤ (2 * Z) ^ (2 / 5 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) hq
      _ = 2 ^ (2 / 5 : ℝ) * Z ^ (2 / 5 : ℝ) := mul_rpow (by norm_num) hZ0.le
      _ ≤ 2 * Z ^ (2 / 5 : ℝ) := by
        gcongr
        calc (2 : ℝ) ^ (2 / 5 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := rpow_one 2
  have hsplit : Z ^ (1 / 2 : ℝ) = Z ^ (2 / 5 : ℝ) * Z ^ (1 / 10 : ℝ) := by
    rw [← rpow_add hZ0]
    norm_num
  have hZ25 : 0 ≤ Z ^ (2 / 5 : ℝ) := by positivity
  calc (d : ℝ) * (M * y) ^ (2 / (d : ℝ)) ≤ d * (2 * Z ^ (2 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hMy (by positivity)
    _ ≤ Z ^ (1 / 2 : ℝ) / 256 := by
        rw [hsplit]
        nlinarith
    _ ≤ M ^ 4 := hM4

theorem x_conv {X x : ℝ} (hX : 0 < X) (hx : X ≤ x) (hx2 : x ≤ 2 * X) :
    X ^ (-(1 + 1 / 250) : ℝ) ≤ 4 * x ^ (-(1 + 1 / 250) : ℝ) := by
  have hx0 : 0 < x := by linarith
  have h1 : (2 * X) ^ (-(1 + 1 / 250) : ℝ) ≤ x ^ (-(1 + 1 / 250) : ℝ) :=
    rpow_le_rpow_of_nonpos hx0 hx2 (by norm_num)
  have h2 : (2 * X) ^ (-(1 + 1 / 250) : ℝ) =
      2 ^ (-(1 + 1 / 250) : ℝ) * X ^ (-(1 + 1 / 250) : ℝ) := mul_rpow (by norm_num) hX.le
  have h3 : (2 : ℝ) ^ (1 + 1 / 250 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + 1 / 250 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have h4 : (2 : ℝ) ^ (1 + 1 / 250 : ℝ) * 2 ^ (-(1 + 1 / 250) : ℝ) = 1 := by
    rw [← rpow_add (by norm_num)]
    norm_num
  have h5 : 0 ≤ X ^ (-(1 + 1 / 250) : ℝ) := by positivity
  calc X ^ (-(1 + 1 / 250) : ℝ)
      = 2 ^ (1 + 1 / 250 : ℝ) * (2 ^ (-(1 + 1 / 250) : ℝ) * X ^ (-(1 + 1 / 250) : ℝ)) := by
        rw [← mul_assoc, h4, one_mul]
    _ ≤ 4 * x ^ (-(1 + 1 / 250) : ℝ) := by
        rw [← h2]
        exact mul_le_mul h3 h1 (by positivity) (by norm_num)

theorem oscerror_piece {d : ℕ} (hd : 5 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000)
    {CA Cp : ℝ} (hCA : 0 ≤ CA) (hCp : 0 ≤ Cp) {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2)
    (hψ : Differentiable ℝ ψ) (hψ' : Differentiable ℝ (deriv ψ)) {M0 M1 M2 : ℝ}
    (hM0 : ∀ x, |ψ x| ≤ M0) (hM1 : ∀ x, |deriv ψ x| ≤ M1) (hM2 : ∀ x, |deriv (deriv ψ) x| ≤ M2) :
    ∃ P₀ : ℝ, 1 < P₀ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ D : Data, P₀ ≤ D.L →
      (∀ a, ∀ j < mainLevels.count (D.bigP a) 0, mainLevels.Admissible (D.bigP a) 0 j) →
      (∀ m : ℕ, 1 ≤ m → ‖D.A m‖ ≤ CA * (m : ℝ) ^ ε) →
      (∀ (l : ℕ) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
        ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), phaseCoeff D.A ψ d ((2 : ℝ) ^ l) r v (-1) n‖ ≤
          Cp * ((2 : ℝ) ^ l) ^ (1 / 2 + ε)) →
      ∀ β Z : ℝ, (512 * (d : ℝ)) ^ 10 ≤ Z → ∀ I : Idx, D.Retained I →
      ∀ x ∈ mainLevels.piece (D.bigP I.1) I.2.1 I.2.2,
        ‖D.S (signedWindow d β ψ Z) x -
            D.Dz (D.mom fun p => D.S (signedWindow d β ψ Z) p) x‖ ≤
          C * Z ^ (1 - 1 / 1000 : ℝ) * x ^ (-(1 + 1 / 250) : ℝ) := by
  obtain ⟨P₀, hP₀, hgram⟩ := piece_gram
  have hK : 0 ≤ oscK M0 M1 M2 := by
    have hM0' : 0 ≤ M0 := (abs_nonneg _).trans (hM0 0)
    have hM1' : 0 ≤ M1 := (abs_nonneg _).trans (hM1 0)
    have hM2' : 0 ≤ M2 := (abs_nonneg _).trans (hM2 0)
    unfold oscK
    positivity
  have hgK : 0 ≤ gramK := by unfold gramK; norm_num
  set C₁ := (1 + 68 * gramK) * (4 * Cp + 64 * (CA * oscK M0 M1 M2)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨P₀, hP₀, 4 * C₁, by positivity, fun D hL hadm0 hA hphase β Z hZ I hI x hx => ?_⟩
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hZ1 : 1 ≤ Z := le_trans (one_le_pow₀ (by linarith)) hZ
  have hZ0 : 0 < Z := by linarith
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
  have hX0 : 0 < D.X I := by linarith
  have hH : 0 < D.H I := mainLevels.len_pos hP0 _
  have hHX : D.H I ≤ D.X I := (len_le_P hP0 _).trans hXP
  have hu : 49 / 100 ≤ mainLevels.u I.2.1 := by
    show (49 / 100 : ℝ) ≤ 49 / 100 + 3 / 100 * (I.2.1 : ℝ)
    have : (0 : ℝ) ≤ I.2.1 := Nat.cast_nonneg _
    linarith
  have hu1 : mainLevels.u I.2.1 ≤ 1 := by have := u_le I.2.1 hi; linarith
  have hHu : D.H I ≤ 2 * D.X I ^ (1 - mainLevels.u I.2.1) :=
    (len_le_two hP1 _).trans (by gcongr)
  have hx0 : D.X I ≤ x := hx.1
  have hx1 : x < D.X I + D.H I := hx.2
  have hx2 : x ≤ 2 * D.X I := by linarith
  unfold Data.Dz
  rw [D.pieceSum_eq hL1 _ hI hx]
  unfold Data.mom
  have hmain : ‖D.S (signedWindow d β ψ Z) x - recover 2 (D.X I) (D.H I)
      (Interpolation.moment 2 (D.X I) (D.H I) fun p => D.S (signedWindow d β ψ Z) p) x‖ ≤
      C₁ * Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ) := by
    have hW : 0 ≤ Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ) := by positivity
    by_cases hXZ : D.X I ≤ Z ^ (7 / 8 : ℝ)
    · set s := 1 / 2 + ε
      have hs0 : 0 ≤ s := by positivity
      set G := 2 * Cp * (2 * Z / D.X I) ^ s
      have hG0 : 0 ≤ G := by positivity
      have hsupp' : Function.support ψ ⊆ Set.Ioo (1 : ℝ) 2 := (subset_tsupport ψ).trans hsupp
      have hg : ∀ y, D.X I ≤ y → y < D.X I + D.H I → ‖D.S (signedWindow d β ψ Z) y‖ ≤ G := by
        intro y hy0 hy1
        have hy : 0 < y := by linarith
        have hy2 : y ≤ 2 * Z ^ (7 / 8 : ℝ) := by linarith
        have hb := S_osc_bound (A := D.A) (d := d) (β := β) hsupp' (C := Cp) (s := s) hCp hs0 hZ0 hy
          (fun l h1 h2 => by
            refine hphase l _ _ ?_ ?_ (by positivity) ?_
            · rw [le_div_iff₀ hZ0]; linarith
            · rw [div_le_iff₀ hZ0]; linarith
            · exact v_small hd hZ hy hy2 h1 h2)
        refine hb.trans ?_
        have hyX : 2 * Z / y ≤ 2 * Z / D.X I := div_le_div_of_nonneg_left (by positivity) hX0 hy0
        have := rpow_le_rpow (by positivity) hyX hs0
        unfold G
        nlinarith
      have hloc := local_err_bound' hX hH hG0 hinv hcard (D.S (signedWindow d β ψ Z)) hg hx0 hx1
      refine hloc.trans ?_
      have hse := small_exponent (s := s) hZ1 hX0 hXZ (by unfold s; linarith)
      calc (1 + 68 * gramK) * G
          ≤ (1 + 68 * gramK) * (2 * Cp * (2 * Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ))) := by
            unfold G
            gcongr
        _ = (1 + 68 * gramK) * (4 * Cp) * (Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ)) := by
            ring
        _ ≤ C₁ * (Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hW
            rw [hC₁]
            gcongr
            have : 0 ≤ 64 * (CA * oscK M0 M1 M2) := by positivity
            linarith
        _ = C₁ * Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ) := by ring
    · push Not at hXZ
      have hdR : (2 : ℝ) ≤ d := by linarith
      have hl := S_localErr_large (β := β) (Z := Z) (A := D.A) hA hε0 hsupp hψ hψ' hM0 hM1 hM2
        hdR hZ1 hX hH hdet hinv hcard hx0 hx1
      have hle := large_exponent (q := 2 / (d : ℝ)) hZ1 hX.le hXZ.le hH.le hHu hu
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd5) hε0 hε
      refine hl.trans ?_
      calc (1 + 68 * gramK) * (CA * oscK M0 M1 M2 * (Z ^ (2 / (d : ℝ) - 1)) ^ 2 *
            (2 * Z / D.X I) ^ 3 * (2 * Z / D.X I) ^ ε * D.H I ^ 2)
          = (1 + 68 * gramK) * (CA * oscK M0 M1 M2) * ((Z ^ (2 / (d : ℝ) - 1)) ^ 2 *
            (2 * Z / D.X I) ^ 3 * (2 * Z / D.X I) ^ ε * D.H I ^ 2) := by ring
        _ ≤ (1 + 68 * gramK) * (CA * oscK M0 M1 M2) *
            (64 * Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ)) := by gcongr
        _ = (1 + 68 * gramK) * (64 * (CA * oscK M0 M1 M2)) *
            (Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ)) := by ring
        _ ≤ C₁ * (Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hW
            rw [hC₁]
            gcongr
            have : 0 ≤ 4 * Cp := by positivity
            linarith
        _ = C₁ * Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ) := by ring
  refine hmain.trans ?_
  have hc := x_conv hX0 hx0 hx2
  have hZw : 0 ≤ C₁ * Z ^ (1 - 1 / 1000 : ℝ) := by positivity
  calc C₁ * Z ^ (1 - 1 / 1000 : ℝ) * D.X I ^ (-(1 + 1 / 250) : ℝ)
      ≤ C₁ * Z ^ (1 - 1 / 1000 : ℝ) * (4 * x ^ (-(1 + 1 / 250) : ℝ)) :=
        mul_le_mul_of_nonneg_left hc hZw
    _ = 4 * C₁ * Z ^ (1 - 1 / 1000 : ℝ) * x ^ (-(1 + 1 / 250) : ℝ) := by ring

theorem oscerror_one {d : ℕ} (hd : 5 ≤ d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200000)
    {A : ℕ → ℂ} {Cp : ℝ} (hCp : 0 ≤ Cp) {ψ : ℝ → ℝ} (hsupp : tsupport ψ ⊆ Set.Ioo 1 2)
    (hphase : ∀ (l : ℕ) (r v : ℝ), 1 / 2 ≤ r → r ≤ 2 → 0 ≤ v → v ≤ ((2 : ℝ) ^ l) ^ 4 →
        ‖∑ n ∈ Ico (2 ^ l) (2 * 2 ^ l), phaseCoeff A ψ d ((2 : ℝ) ^ l) r v (-1) n‖ ≤
          Cp * ((2 : ℝ) ^ l) ^ (1 / 2 + ε))
    {β Z : ℝ} (hZ : (512 * (d : ℝ)) ^ 10 ≤ Z) :
    ‖∑' m : ℕ, A m * signedWindow d β ψ Z ((m : ℝ) * 1)‖ ≤ 4 * Cp * Z ^ (1 - 1 / 1000 : ℝ) := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hZ1 : 1 ≤ Z := le_trans (one_le_pow₀ (by linarith)) hZ
  have hZ0 : 0 < Z := by linarith
  have hZd : 2 * (d : ℝ) ≤ Z := by
    have h1 : 2 * (d : ℝ) ≤ 512 * d := by linarith
    have h2 : 512 * (d : ℝ) ≤ (512 * d) ^ 10 := by
      have : (1 : ℝ) ≤ 512 * d := by linarith
      calc 512 * (d : ℝ) = (512 * d) ^ 1 := (pow_one _).symm
        _ ≤ (512 * d) ^ 10 := pow_le_pow_right₀ this (by norm_num)
    linarith
  have hsupp' : Function.support ψ ⊆ Set.Ioo (1 : ℝ) 2 := (subset_tsupport ψ).trans hsupp
  set s := 1 / 2 + ε with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hs2 : s ≤ 1 - 1 / 1000 := by rw [hs]; linarith
  have hb := S_osc_bound (A := A) (d := d) (β := β) hsupp' (C := Cp) (s := s) hCp hs0 hZ0 one_pos
    (fun l h1 h2 => by
      rw [mul_one] at h1 h2
      have hM1 : (d : ℝ) ≤ 2 ^ l := by linarith
      have hMpos : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
      refine hphase l _ _ ?_ ?_ (by positivity) ?_
      · rw [mul_one, le_div_iff₀ hZ0]; linarith
      · rw [mul_one, div_le_iff₀ hZ0]; linarith
      · rw [mul_one]
        have hq : 2 / (d : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have h3 : ((2 : ℝ) ^ l) ^ (2 / (d : ℝ)) ≤ 2 ^ l := by
          calc ((2 : ℝ) ^ l) ^ (2 / (d : ℝ)) ≤ ((2 : ℝ) ^ l) ^ (1 : ℝ) :=
                rpow_le_rpow_of_exponent_le hMpos hq
            _ = 2 ^ l := rpow_one _
        calc (d : ℝ) * ((2 : ℝ) ^ l) ^ (2 / (d : ℝ)) ≤ 2 ^ l * 2 ^ l :=
              mul_le_mul hM1 h3 (by positivity) (by positivity)
          _ ≤ (2 ^ l) ^ 4 := by
              have hMM : (1 : ℝ) ≤ 2 ^ l * 2 ^ l := one_le_mul_of_one_le_of_one_le hMpos hMpos
              calc (2 : ℝ) ^ l * 2 ^ l = 2 ^ l * 2 ^ l * 1 := (mul_one _).symm
                _ ≤ 2 ^ l * 2 ^ l * (2 ^ l * 2 ^ l) :=
                    mul_le_mul_of_nonneg_left hMM (by positivity)
                _ = (2 ^ l) ^ 4 := by ring)
  simp only [div_one] at hb
  refine hb.trans ?_
  have h1 : (2 * Z) ^ s ≤ 2 * Z ^ (1 - 1 / 1000 : ℝ) := by
    calc (2 * Z) ^ s = 2 ^ s * Z ^ s := mul_rpow (by norm_num) hZ0.le
      _ ≤ 2 * Z ^ (1 - 1 / 1000 : ℝ) := by
        gcongr
        calc (2 : ℝ) ^ s ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hs1
          _ = 2 := rpow_one 2
  calc 2 * Cp * (2 * Z) ^ s ≤ 2 * Cp * (2 * Z ^ (1 - 1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * Cp * Z ^ (1 - 1 / 1000 : ℝ) := by ring

end Selberg.MainFinish

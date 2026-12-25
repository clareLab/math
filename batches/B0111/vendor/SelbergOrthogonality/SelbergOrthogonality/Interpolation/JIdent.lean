module

public import SelbergOrthogonality.Interpolation.JSum

@[expose] public section

noncomputable section

open Finset Real Set MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace Selberg.Interpolation

namespace Data

variable (D : Data)

theorem phi_sum_le {Cb η : ℝ} (hb : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η)
    (hCb : 0 ≤ Cb) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (z : Idx → Fin 2 → ℂ) {I : Idx}
    (hok : PieceOK (D.X I) (D.H I)) {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun m : ℕ => ‖D.b m * D.phi z I (m * x)‖) ∧
      ∑' m : ℕ, ‖D.b m * D.phi z I (m * x)‖ ≤
        16 * gramK * Cb * D.X I ^ η * Real.log (D.X I) * ‖z I‖ := by
  obtain ⟨hX, hH, hHX, -, hYH, hinv⟩ := hok
  have hx0 : 0 < x := by linarith
  have hz : ∀ m ∉ Finset.Ico ⌈D.X I / x⌉₊ ⌈(D.X I + D.H I) / x⌉₊,
      ‖D.b m * D.phi z I (m * x)‖ = 0 := by
    intro m hm
    have : D.phi z I (m * x) = 0 := by
      unfold phi
      exact ite_eq_right fun h => hm ((D.mem_piece_m I hx0 m).mp h.2)
    rw [this, mul_zero, norm_zero]
  refine ⟨summable_of_ne_finset_zero hz, ?_⟩
  rw [tsum_eq_sum hz]
  have hK : 0 ≤ gramK := by unfold gramK; norm_num
  have hlog : 0 ≤ Real.log (D.X I) := Real.log_nonneg hX.le
  have hX0 : 0 < D.X I := by linarith
  have hH1 : 1 ≤ D.H I := le_trans (one_le_rpow hX.le (by norm_num)) hYH
  have hXη : 0 ≤ D.X I ^ η := rpow_nonneg hX0.le _
  set T := (2 * Cb * D.X I ^ η) * (4 * gramK * Real.log (D.X I) / D.H I * ‖z I‖) with hT
  have hT0 : 0 ≤ T := by positivity
  have hterm : ∀ m ∈ Finset.Ico ⌈D.X I / x⌉₊ ⌈(D.X I + D.H I) / x⌉₊,
      ‖D.b m * D.phi z I (m * x)‖ ≤ T := by
    intro m _
    unfold phi
    split_ifs with hc
    · have h12 : D.X I ≤ m * x ∧ m * x < D.X I + D.H I := hc.2
      have hm1 : 1 ≤ m := by
        refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
        rw [h0, Nat.cast_zero, zero_mul] at h12
        linarith [h12.1]
      have hm2 : (m : ℝ) ≤ 2 * D.X I := by
        have : (m : ℝ) ≤ m * x := le_mul_of_one_le_right (Nat.cast_nonneg m) hx
        linarith [h12.2]
      have hbm : ‖D.b m‖ ≤ 2 * Cb * D.X I ^ η := by
        refine (hb m hm1).trans ?_
        have e1 : (m : ℝ) ^ η ≤ (2 * D.X I) ^ η := rpow_le_rpow (Nat.cast_nonneg m) hm2 hη0
        rw [mul_rpow (by norm_num) hX0.le] at e1
        have e2 : (2 : ℝ) ^ η ≤ 2 := by
          calc (2 : ℝ) ^ η ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) hη1
            _ = 2 := rpow_one 2
        have e3 : (2 : ℝ) ^ η * D.X I ^ η ≤ 2 * D.X I ^ η := mul_le_mul_of_nonneg_right e2 hXη
        nlinarith
      have hrec := recover_norm_le 2 hX hH hK hinv (z I) (fun r => norm_le_pi_norm (z I) r)
        h12.1 h12.2
      have hrec' : ‖recover 2 (D.X I) (D.H I) (z I) (m * x)‖ ≤
          4 * gramK * Real.log (D.X I) / D.H I * ‖z I‖ := by
        refine hrec.trans (le_of_eq ?_)
        push_cast
        ring
      rw [norm_mul]
      exact mul_le_mul hbm hrec' (norm_nonneg _) (by positivity)
    · rw [mul_zero, norm_zero]
      exact hT0
  refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have hcard : ((Finset.Ico ⌈D.X I / x⌉₊ ⌈(D.X I + D.H I) / x⌉₊).card : ℝ) ≤ 2 * D.H I := by
    rw [Nat.card_Ico]
    have hle : ⌈D.X I / x⌉₊ ≤ ⌈(D.X I + D.H I) / x⌉₊ :=
      Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hx0.le)
    rw [Nat.cast_sub hle]
    have h3 := Nat.ceil_lt_add_one (show 0 ≤ (D.X I + D.H I) / x by positivity)
    have h4 := Nat.le_ceil (D.X I / x)
    have h5 : D.H I / x ≤ D.H I := div_le_self hH.le hx
    have e : (D.X I + D.H I) / x = D.X I / x + D.H I / x := add_div _ _ _
    linarith
  calc ((Finset.Ico ⌈D.X I / x⌉₊ ⌈(D.X I + D.H I) / x⌉₊).card : ℝ) * T ≤ 2 * D.H I * T :=
        mul_le_mul_of_nonneg_right hcard hT0
    _ = 16 * gramK * Cb * D.X I ^ η * Real.log (D.X I) * ‖z I‖ := by
        rw [hT]
        field_simp
        ring

theorem J_eq (hL : 1 ≤ D.L) {Cb η : ℝ} (hb : ∀ m : ℕ, 1 ≤ m → ‖D.b m‖ ≤ Cb * (m : ℝ) ^ η)
    (hCb : 0 ≤ Cb) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (z : Idx → Fin 2 → ℂ)
    (hok : ∀ I, D.Retained I → PieceOK (D.X I) (D.H I)) {G : Idx → ℝ} (hG0 : ∀ I, 0 ≤ G I)
    (hG : Summable G)
    (hGb : ∀ I, D.Retained I → 16 * gramK * Cb * D.X I ^ η * Real.log (D.X I) * ‖z I‖ ≤ G I)
    {x : ℝ} (hx : (D.L : ℝ) ≤ x) :
    Summable (fun I => ‖D.Jt z I x‖) ∧ D.J z x = ∑' I, D.Jt z I x := by
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast hL) hx
  have hFI : ∀ I, Summable (fun m : ℕ => ‖D.b m * D.phi z I (m * x)‖) ∧
      ∑' m : ℕ, ‖D.b m * D.phi z I (m * x)‖ ≤ G I := by
    intro I
    by_cases hI : D.Retained I
    · obtain ⟨h1, h2⟩ := D.phi_sum_le hb hCb hη0 hη1 z (hok I hI) hx1
      exact ⟨h1, h2.trans (hGb I hI)⟩
    · have h0 : ∀ m : ℕ, ‖D.b m * D.phi z I (m * x)‖ = 0 := fun m => by
        have : D.phi z I (m * x) = 0 := by
          unfold phi
          exact ite_eq_right fun h => hI h.1
        rw [this, mul_zero, norm_zero]
      simp only [h0, tsum_zero]
      exact ⟨summable_zero, hG0 I⟩
  have hU : Summable (fun p : Idx × ℕ => ‖D.b p.2 * D.phi z p.1 (p.2 * x)‖) :=
    (summable_prod_of_nonneg (fun p => norm_nonneg _)).mpr ⟨fun I => (hFI I).1,
      Summable.of_nonneg_of_le (fun I => tsum_nonneg fun m => norm_nonneg _) (fun I => (hFI I).2) hG⟩
  have hU' : Summable (Function.uncurry fun (I : Idx) (m : ℕ) => D.b m * D.phi z I (m * x)) :=
    hU.of_norm
  have hJt : ∀ I, ‖D.Jt z I x‖ ≤ G I := fun I => by
    rw [D.Jt_eq z I hx]
    exact (norm_tsum_le_tsum_norm (hFI I).1).trans (hFI I).2
  refine ⟨Summable.of_nonneg_of_le (fun I => norm_nonneg _) hJt hG, ?_⟩
  unfold J
  rw [ite_eq_right (not_lt.mpr hx)]
  simp_rw [D.Dz_eq hL, ← tsum_mul_left]
  rw [hU'.tsum_comm]
  exact tsum_congr fun I => (D.Jt_eq z I hx).symm

theorem S_le {f : ℝ → ℂ} {C CA : ℝ} (hA : ∀ m, ‖D.A m‖ ≤ CA * m)
    (hf : ∀ x : ℝ, 0 ≤ x → x ^ 4 * ‖f x‖ ≤ C) {y : ℝ} (hy : 0 < y) :
    ‖D.S f y‖ ≤ CA * C * (∑' m : ℕ, 1 / (m : ℝ) ^ 3) * y ^ (-4 : ℝ) := by
  have hC : 0 ≤ C := by
    have := hf 0 le_rfl
    simpa using this
  have hCA : 0 ≤ CA := by
    have := hA 1
    rw [Nat.cast_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hy4 : y ^ (-4 : ℝ) = 1 / y ^ 4 := by
    rw [rpow_neg hy.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]
  have hterm : ∀ m : ℕ, ‖D.A m * f (m * y)‖ ≤ CA * C * y ^ (-4 : ℝ) * (1 / (m : ℝ) ^ 3) := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      simp
    · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
      have hmy : 0 < (m : ℝ) * y := mul_pos hm0 hy
      have hfm : ‖f (m * y)‖ ≤ C / ((m : ℝ) * y) ^ 4 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hf _ hmy.le
      rw [norm_mul, hy4]
      calc ‖D.A m‖ * ‖f (m * y)‖ ≤ (CA * m) * (C / ((m : ℝ) * y) ^ 4) :=
            mul_le_mul (hA m) hfm (norm_nonneg _) (by positivity)
        _ = CA * C * (1 / y ^ 4) * (1 / (m : ℝ) ^ 3) := by
            field_simp
  have hs : Summable fun m : ℕ => CA * C * y ^ (-4 : ℝ) * (1 / (m : ℝ) ^ 3) :=
    (summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
  have hn : Summable fun m : ℕ => ‖D.A m * f (m * y)‖ :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hterm hs
  unfold S
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hterm hs).trans (le_of_eq ?_))
  rw [tsum_mul_left]
  ring

end Data

end Selberg.Interpolation

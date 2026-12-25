module

public import SelbergOrthogonality.DensityUpper.Decomp

@[expose] public section

noncomputable section
open Real Filter Set MeasureTheory
open scoped ENNReal
namespace Selberg

theorem piece_measure {a μ : Coeff} (hμ : a * μ = 1) (hHm : MeanSquare (absC a * absC μ))
    {η : ℝ} (hη : 0 < η) (kmax : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T X Y v W u : ℝ) (j : ℕ), 1 ≤ T → 1 ≤ X → X ≤ Y → T ≤ Y → u ≤ v →
      3 * (1 - u) < 1 → 0 < 1 - u → 1 ≤ W → √T ≤ X ^ (kmax + 1) →
      volume {t : ℝ | t ∈ Icc (T / 2) (4 * T) ∧
          W⁻¹ < ‖LSeries ⇑(piece (merr a μ X Y) X j) (line v t)‖} ≤
        ENNReal.ofReal (K * Real.log (2 * T) *
          ((6 * X * Y) ^ (2 * (1 - u) + η) * W ^ (2 * (kmax + 1)) +
            T ^ (3 * (1 - u)) * (6 * X * Y) ^ (3 * η) * W ^ (6 * (kmax + 1)))) := by
  classical
  have hH : NR (absC a * absC μ) := (NR_absC a).mul (NR_absC μ)
  choose K hK0 hK using fun k => block_measure hH hHm k hη
  set Km := ∑ k ∈ Finset.range (kmax + 1), K k with hKm
  have hKm0 : 0 ≤ Km := Finset.sum_nonneg fun k _ => hK0 k
  refine ⟨Km, hKm0, ?_⟩
  intro T X Y v W u j hT hX hXY hTY huv hu3 hu0 hW hTX
  set c := merr a μ X Y
  set f := piece c X j with hfdef
  set P := X * 2 ^ j with hPdef
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  have hXP : X ≤ P := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  have hY0 : 0 < Y := by linarith
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hB₁ : 0 ≤ (6 * X * Y) ^ (2 * (1 - u) + η) * W ^ (2 * (kmax + 1)) := by positivity
  have hB₂ : 0 ≤ T ^ (3 * (1 - u)) * (6 * X * Y) ^ (3 * η) * W ^ (6 * (kmax + 1)) := by positivity
  by_cases hz : ∀ n, f n = 0
  · have hf0 : ⇑f = 0 := funext hz
    have : {t : ℝ | t ∈ Icc (T / 2) (4 * T) ∧ W⁻¹ < ‖LSeries ⇑f (line v t)‖} = ∅ := by
      ext t
      simp only [hf0, LSeries_zero, Pi.zero_apply, norm_zero, mem_empty_iff_false, iff_false]
      intro ⟨_, h⟩
      have : (0 : ℝ) < W⁻¹ := inv_pos.mpr (by linarith)
      linarith
    rw [this, measure_empty]
    exact bot_le
  push Not at hz
  obtain ⟨n₀, hn₀⟩ := hz
  obtain ⟨⟨hPn, _⟩, hcn⟩ := piece_ne_zero hn₀
  have hn₀lt : n₀ < (⌊2 * Y⌋₊ + 1) * (⌊X⌋₊ + 1) := by
    by_contra hge
    exact hcn (merr_large a μ hX hY0 n₀ (not_lt.mp hge))
  have hP6 : P < 6 * X * Y := by
    have h1 : ((n₀ : ℕ) : ℝ) < (((⌊2 * Y⌋₊ + 1) * (⌊X⌋₊ + 1) : ℕ) : ℝ) := by exact_mod_cast hn₀lt
    push_cast at h1
    have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h3 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have h4 : ((⌊2 * Y⌋₊ : ℝ) + 1) * ((⌊X⌋₊ : ℝ) + 1) ≤ (2 * Y + 1) * (X + 1) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith
  have hex : ∃ k : ℕ, √T ≤ P ^ (k + 1) :=
    ⟨kmax, hTX.trans (pow_le_pow_left₀ (by linarith) hXP _)⟩
  set k := Nat.find hex with hkdef
  have hk : √T ≤ P ^ (k + 1) := Nat.find_spec hex
  have hkle : k ≤ kmax := Nat.find_min' hex (hTX.trans (pow_le_pow_left₀ (by linarith) hXP _))
  set N := P ^ (k + 1) with hNdef
  have hN1 : 1 ≤ N := one_le_pow₀ hP1
  have hN0 : 0 < N := by linarith
  have hsT : 0 < √T := Real.sqrt_pos.mpr hT0
  have hN6 : N ≤ 6 * X * Y := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hNdef, hk0, zero_add, pow_one]; exact hP6.le
    · obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hmin : ¬ √T ≤ P ^ (k' + 1) := Nat.find_min hex (by omega)
      rw [← hk'] at hmin
      push Not at hmin
      have hPk : P ≤ P ^ k := le_self_pow₀ hP1 (by omega)
      have hNT : N < T := by
        calc N = P ^ k * P := by rw [hNdef, pow_succ]
          _ < √T * √T := mul_lt_mul'' hmin (hPk.trans_lt hmin) (by positivity) (by linarith)
          _ = T := Real.mul_self_sqrt hT0.le
      nlinarith
  have hsupp : ∀ n, f n ≠ 0 → P < n ∧ (n : ℝ) ≤ 2 * P := by
    intro n hn
    obtain ⟨⟨h1, h2⟩, _⟩ := piece_ne_zero hn
    refine ⟨h1, ?_⟩
    rw [pow_succ] at h2
    linarith
  have hfH : ∀ n, ‖f n‖ ≤ ‖(absC a * absC μ) n‖ := fun n =>
    (piece_norm_le c X j n).trans (merr_norm_le hμ hX hXY n)
  have hv0 : 0 ≤ v := by linarith
  refine (hK k f P T v W hfH hsupp hP1 hT hv0 hW).trans (ENNReal.ofReal_le_ofReal ?_)
  have hKk : K k ≤ Km := Finset.single_le_sum (fun i _ => hK0 i) (Finset.mem_range.mpr (by omega))
  have hA1 : N ^ (2 + η - 2 * v) * W ^ (2 * (k + 1)) ≤
      (6 * X * Y) ^ (2 * (1 - u) + η) * W ^ (2 * (kmax + 1)) := by
    apply mul_le_mul _ (pow_le_pow_right₀ hW (by omega)) (by positivity) (by positivity)
    calc N ^ (2 + η - 2 * v) ≤ N ^ (2 * (1 - u) + η) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      _ ≤ (6 * X * Y) ^ (2 * (1 - u) + η) := Real.rpow_le_rpow hN0.le hN6 (by linarith)
  have hA2 : T * N ^ (4 + 3 * η - 6 * v) * W ^ (6 * (k + 1)) ≤
      T ^ (3 * (1 - u)) * (6 * X * Y) ^ (3 * η) * W ^ (6 * (kmax + 1)) := by
    apply mul_le_mul _ (pow_le_pow_right₀ hW (by omega)) (by positivity) (by positivity)
    have e1 : N ^ (6 * (1 - u) - 2 + 3 * η) = N ^ (6 * (1 - u) - 2) * N ^ (3 * η) :=
      Real.rpow_add hN0 _ _
    have e2 : √T ^ (6 * (1 - u) - 2) = T ^ (3 * (1 - u) - 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]
      congr 1; ring
    have e3 : T * T ^ (3 * (1 - u) - 1) = T ^ (3 * (1 - u)) := by
      rw [mul_comm, ← Real.rpow_add_one hT0.ne']
      congr 1; ring
    calc T * N ^ (4 + 3 * η - 6 * v) ≤ T * N ^ (6 * (1 - u) - 2 + 3 * η) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hT0.le
      _ = T * (N ^ (6 * (1 - u) - 2) * N ^ (3 * η)) := by rw [e1]
      _ ≤ T * (√T ^ (6 * (1 - u) - 2) * (6 * X * Y) ^ (3 * η)) := by
          have h6 : 6 * (1 - u) - 2 ≤ 0 := by linarith
          have h3 : 0 ≤ 3 * η := by linarith
          apply mul_le_mul_of_nonneg_left _ hT0.le
          exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hsT hk h6)
            (Real.rpow_le_rpow hN0.le hN6 h3) (by positivity) (by positivity)
      _ = T ^ (3 * (1 - u)) * (6 * X * Y) ^ (3 * η) := by
          rw [e2, ← mul_assoc, e3]
  calc K k * Real.log (2 * T) * (N ^ (2 + η - 2 * v) * W ^ (2 * (k + 1)) +
        T * N ^ (4 + 3 * η - 6 * v) * W ^ (6 * (k + 1)))
      ≤ Km * Real.log (2 * T) * ((6 * X * Y) ^ (2 * (1 - u) + η) * W ^ (2 * (kmax + 1)) +
          T ^ (3 * (1 - u)) * (6 * X * Y) ^ (3 * η) * W ^ (6 * (kmax + 1))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hKk hlog) (add_le_add hA1 hA2)
          (by positivity) (by positivity)

end Selberg

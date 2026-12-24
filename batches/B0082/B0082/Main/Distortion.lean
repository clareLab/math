module

public import B0082.Main.Family
public import B0082.Network.Cycle
public import B0082.Distortion.Inequality
public import B0082.Distortion.Network

@[expose] public section

universe u

namespace B0082

open B0073 B0073.Network

open Real

theorem distortion_lower_bound : Statements.DistortionLowerBound.{u} := by
  obtain ⟨K, _, _, _, hK, hfam⟩ := exists_component_family Nat.prime_two
  set r := 2 * Nat.clog 2 5
  have hr : 0 < r := by
    have h5 : 5 ≤ 2 ^ Nat.clog 2 5 := Nat.le_pow_clog (by norm_num) 5
    have h0 : Nat.clog 2 5 ≠ 0 := by
      intro h0
      rw [h0] at h5
      norm_num at h5
    omega
  set Q := Fintype.card K
  have hQ2 : 2 ≤ Q := by
    rw [hK]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (x := 2⁻¹) (by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hlogQ : (1 : ℝ) / 2 ≤ Real.log Q :=
    hlog2.trans (Real.log_le_log (by norm_num) hQr)
  set lam : ℝ := (Q : ℝ) * Q + 1 with hlam
  have hlam0 : 0 < lam := by
    rw [hlam]
    positivity
  have hc0 : 0 < 1 / (8 * π * lam * Real.log Q) := by
    apply div_pos one_pos
    exact mul_pos (mul_pos (mul_pos (by norm_num) pi_pos) hlam0) (by linarith)
  refine ⟨1 / (8 * π * lam * Real.log Q), hc0, 4 * Q ^ 12, fun M hM => ?_⟩
  have hQ4 : 1 < Q ^ 4 := by
    have : 2 ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hQ2 4
    omega
  have hM4 : (Q ^ 4) ^ 3 ≤ M / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc (Q ^ 4) ^ 3 * 4 = 4 * Q ^ 12 := by ring
      _ ≤ M := hM
  set m := Nat.log (Q ^ 4) (M / 4)
  have hm3 : 3 ≤ m := Nat.le_log_of_pow_le hQ4 hM4
  have hM40 : M / 4 ≠ 0 := by
    have : 1 ≤ (Q ^ 4) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hpow : (Q ^ 4) ^ m ≤ M / 4 := Nat.pow_log_le_self (Q ^ 4) hM40
  have hlt : M / 4 < (Q ^ 4) ^ (m + 1) := Nat.lt_pow_succ_log_self hQ4 (M / 4)
  obtain ⟨N, hsimple, hconn, hcap, hleaf, -, hS, hE, hV, hcyc, hcert⟩ := hfam m hm3
  have hVM : Fintype.card N.V ≤ M := by
    calc Fintype.card N.V ≤ 4 * Q ^ (4 * m) := hV
      _ = 4 * (Q ^ 4) ^ m := by rw [pow_mul]
      _ ≤ 4 * (M / 4) := Nat.mul_le_mul_left 4 hpow
      _ ≤ M := Nat.mul_div_le M 4
  let ι : N.V → Fin M := fun v => Fin.castLE hVM (Fintype.equivFin N.V v)
  have hι : Function.Injective ι := fun a b h =>
    (Fintype.equivFin N.V).injective (Fin.castLE_injective hVM h)
  have : Nonempty N.S := Fintype.card_pos_iff.1 hS
  have hloop := hsimple.1
  have hterm : ∀ i, N.src i ≠ N.snk i := fun i => hleaf.2.2.1 i i
  have hcone : ∀ d ∈ strassenMetricCone.{u} (Fin M),
      ∑ i, d (ι (N.src i)) (ι (N.snk i)) ≤ ∑ e, d (ι (N.ends e).1) (ι (N.ends e).2) :=
    fun d hd => Network.sum_le_sum_of_mem_strassenMetricCone hr hK hcert hcap hloop hterm hι hd
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm0' : (m : ℝ) ≠ 0 := hm0.ne'
  have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  obtain ⟨X, hX, hXc, x, hcat, hdim, hpieces, hinj, hbound⟩ :=
    distortion_of_network.{u} N ι hι (ℓ := 2 * π / m) (m := m) (r := m - 1)
      (div_pos (by positivity) hm0)
      (by
        rw [div_lt_iff₀ hm0]
        nlinarith [pi_pos])
      hconn (fun v c hc => N.girth_le_length_of_isCycle hcyc c hc)
      (le_of_eq (by rw [div_mul_cancel₀ _ hm0']))
      (fun i q => by
        have := N.girth_le_walk_length_add_one hcyc i q
        omega)
      (by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, div_mul_eq_mul_div,
          le_div_iff₀ hm0]
        nlinarith [pi_pos])
      hloop hterm hcone
  refine ⟨X, hX, hXc, x, hcat, hdim, hpieces, hinj, fun d hd L hL => ?_⟩
  have hb := hbound d hd L hL
  have hSr : (0 : ℝ) < Fintype.card N.S := by exact_mod_cast hS
  have hEr : (Fintype.card N.E : ℝ) ≤ lam * Fintype.card N.S := by
    have h : ((Fintype.card N.E : ℕ) : ℝ) ≤ ((Q * Q + 1) * Fintype.card N.S : ℕ) := by
      exact_mod_cast hE
    push_cast at h
    rw [hlam]
    exact h
  have hLℓ : 0 ≤ L * (2 * π / m) := by
    by_contra hneg
    push Not at hneg
    have : L * (2 * π / m) * Fintype.card N.E ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)
    linarith
  have h6 : 2 * (Fintype.card N.S : ℝ) ≤ (L * (2 * π / m) * lam) * Fintype.card N.S := by
    have := hb.trans (mul_le_mul_of_nonneg_left hEr hLℓ)
    linarith
  have h7 : (2 : ℝ) ≤ L * (2 * π / m) * lam := le_of_mul_le_mul_right h6 hSr
  have h8 : (m : ℝ) ≤ π * lam * L := by
    rw [show L * (2 * π / m) * lam = (2 * π * lam * L) / m by ring, le_div_iff₀ hm0] at h7
    linarith
  set T := (Q ^ 4) ^ (m + 1) with hT
  have hMT : M ≤ 4 * T := by omega
  have hMpos : (0 : ℝ) < M := by
    have : 1 ≤ M := by omega
    exact_mod_cast this
  have hQpos : (0 : ℝ) < Q := by linarith
  have hlogM : Real.log M ≤ 8 * m * Real.log Q := by
    have h1 : Real.log M ≤ Real.log (4 * (Q : ℝ) ^ (4 * (m + 1))) := by
      apply Real.log_le_log hMpos
      have : ((M : ℕ) : ℝ) ≤ ((4 * T : ℕ) : ℝ) := by exact_mod_cast hMT
      rw [hT, ← pow_mul] at this
      push_cast at this
      exact this
    have h2 := log_four_mul_pow_le hQpos (4 * (m + 1))
    push_cast at h2
    nlinarith [mul_nonneg (sub_nonneg.2 hm3r) (sub_nonneg.2 hlogQ)]
  have hlogQ0 : 0 < Real.log Q := by linarith
  calc 1 / (8 * π * lam * Real.log Q) * Real.log M
      ≤ 1 / (8 * π * lam * Real.log Q) * (8 * m * Real.log Q) :=
        mul_le_mul_of_nonneg_left hlogM hc0.le
    _ = m / (π * lam) := by
        have hπ0 := pi_pos.ne'
        have hl0 := hlam0.ne'
        have hq0 := hlogQ0.ne'
        field_simp
    _ ≤ L := by
        rw [div_le_iff₀ (mul_pos pi_pos hlam0)]
        linarith

end B0082

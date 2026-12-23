module

public import B0077.Determinant.ChoiBound

@[expose] public section

namespace B0077

open Finset Matrix Equiv

section Averages

variable {r K : ℕ}

theorem sum_meanSquare (hK : 0 < K) :
    ∑ c : Fin K → Fin r → Fin r → Fin 2, meanSquare c = (2 ^ (r * r)) ^ K := by
  obtain ⟨h1, -, -, -⟩ := expectation_sum_moments (sum_blockWeight r)
    (sum_blockWeight_mul_amplitudeDeviation r) K
  rw [expectation_blockWeight] at h1
  have hP : ((1 / 2 : ℝ) ^ (r * r)) ^ K ≠ 0 := by positivity
  have h0 : ∑ c : Fin K → Fin r → Fin r → Fin 2, ∑ l, amplitudeDeviation (c l) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hP
    · exact h
  have e : ∀ c : Fin K → Fin r → Fin r → Fin 2,
      meanSquare c = 1 + (∑ l, amplitudeDeviation (c l)) / K := fun c => by
    rw [← meanSquare_sub_one hK]
    ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_div, h0, zero_div, add_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem sum_sqrt_meanSquare_ge (hK : 0 < K) :
    (2 ^ (r * r)) ^ K * (1 - (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) / (2 * K)) ≤
      ∑ c : Fin K → Fin r → Fin r → Fin 2, Real.sqrt (meanSquare c) := by
  obtain ⟨h1, h2, -, -⟩ := expectation_sum_moments (sum_blockWeight r)
    (sum_blockWeight_mul_amplitudeDeviation r) K
  rw [expectation_blockWeight] at h1 h2
  set M2 := ∑ X, blockWeight r X * amplitudeDeviation X ^ 2
  set N : ℝ := (2 ^ (r * r)) ^ K
  have hP : ((1 / 2 : ℝ) ^ (r * r)) ^ K * N = 1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  have hs1 : ∑ c : Fin K → Fin r → Fin r → Fin 2, ∑ l, amplitudeDeviation (c l) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hs2 : ∑ c : Fin K → Fin r → Fin r → Fin 2, (∑ l, amplitudeDeviation (c l)) ^ 2 =
      N * (K * M2) := by
    calc ∑ c : Fin K → Fin r → Fin r → Fin 2, (∑ l, amplitudeDeviation (c l)) ^ 2 =
        (N * ((1 / 2 : ℝ) ^ (r * r)) ^ K) * ∑ c : Fin K → Fin r → Fin r → Fin 2,
          (∑ l, amplitudeDeviation (c l)) ^ 2 := by rw [mul_comm N, hP, one_mul]
      _ = N * (K * M2) := by rw [mul_assoc, h2]
  have hcard : ∑ _c : Fin K → Fin r → Fin r → Fin 2, (1 : ℝ) = N := by
    simp [N, ← pow_mul]
  calc N * (1 - M2 / (2 * K)) =
      ∑ c : Fin K → Fin r → Fin r → Fin 2, (1 + (∑ l, amplitudeDeviation (c l)) / K / 2 -
        ((∑ l, amplitudeDeviation (c l)) / K) ^ 2 / 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcard, ← Finset.sum_div,
          ← Finset.sum_div, hs1, ← Finset.sum_div]
        simp only [div_pow, ← Finset.sum_div, hs2]
        field_simp
        ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun c _ => ?_
        have h := sqrt_ge_mul_three_sub_div (meanSquare_nonneg c)
        have e := meanSquare_sub_one hK c
        have : meanSquare c = 1 + (∑ l, amplitudeDeviation (c l)) / K := by linarith
        rw [this] at h ⊢
        nlinarith [h]

end Averages

theorem norm_sum_star_mul_le_frobeniusNorm {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    ‖∑ y, ∑ x, star (A y x) * B y x‖ ≤ frobeniusNorm A * frobeniusNorm B := by
  have h := norm_dotProduct_le (fun p : m × m => A p.1 p.2) (fun p => B p.1 p.2)
  have hA : euclideanNorm (fun p : m × m => A p.1 p.2) = frobeniusNorm A := by
    rw [euclideanNorm, frobeniusNorm, Fintype.sum_prod_type]
  have hB : euclideanNorm (fun p : m × m => B p.1 p.2) = frobeniusNorm B := by
    rw [euclideanNorm, frobeniusNorm, Fintype.sum_prod_type]
  rw [hA, hB, dotProduct, Fintype.sum_prod_type] at h
  exact h

theorem norm_sum_star_mul_comm {m : Type*} [Fintype m] (A B : Matrix m m ℂ) :
    ‖∑ y, ∑ x, star (A y x) * B y x‖ = ‖∑ y, ∑ x, star (B y x) * A y x‖ := by
  rw [← norm_star]
  congr 1
  simp only [star_sum, star_mul, star_star]

theorem sqrt_natCast_pow_ten (r : ℕ) : Real.sqrt ((r ^ 10 : ℕ) : ℝ) = (r : ℝ) ^ 5 := by
  rw [show ((r ^ 10 : ℕ) : ℝ) = ((r : ℝ) ^ 5) ^ 2 by push_cast; ring,
    Real.sqrt_sq (by positivity)]

theorem frobeniusNorm_determinantOperator {r : ℕ} (hr : 2 ≤ r)
    (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1)) :
    frobeniusNorm (determinantOperator (r := r) hn) = Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) := by
  have hK : 0 < r ^ 10 := pow_pos (by omega) _
  have h := frobeniusNorm_sq_determinantOperator hn
  rw [sum_meanSquare hK, ← pow_mul, ← pow_add] at h
  rw [show r ^ 10 + r * r * r ^ 10 = r ^ 10 * (r ^ 2 + 1) by ring] at h
  rw [← h, Real.sqrt_sq (frobeniusNorm_nonneg _)]

theorem sqrt_two_pow_div_le {f s N : ℕ} (h : f + 2 * s ≤ N) :
    Real.sqrt ((2 : ℝ) ^ f / 2 ^ N) ≤ (1 / 2) ^ s := by
  have hN : (0 : ℝ) < 2 ^ N := by positivity
  rw [show ((1 : ℝ) / 2) ^ s = Real.sqrt (((1 / 2) ^ s) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  obtain ⟨k, rfl⟩ : ∃ k, N = f + 2 * s + k := ⟨N - (f + 2 * s), by omega⟩
  rw [div_le_iff₀ hN, ← pow_mul, pow_add, pow_add]
  have : ((1 : ℝ) / 2) ^ (s * 2) * 2 ^ (2 * s) = 1 := by
    rw [mul_comm s 2, ← mul_pow]
    norm_num
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  calc (2 : ℝ) ^ f = 2 ^ f * 1 := by ring
    _ ≤ 2 ^ f * 2 ^ k := by gcongr
    _ = (1 / 2) ^ (s * 2) * (2 ^ f * 2 ^ (2 * s) * 2 ^ k) := by
        rw [show (1 / 2 : ℝ) ^ (s * 2) * (2 ^ f * 2 ^ (2 * s) * 2 ^ k) =
          2 ^ f * 2 ^ k * ((1 / 2) ^ (s * 2) * 2 ^ (2 * s)) by ring, this, mul_one]

theorem norm_term_le {r : ℕ} (hr : 2 ≤ r) (hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1))
    (π : Perm (Fin (r ^ 10 * (r ^ 2 + 1)))) (V : Fin (r ^ 10 * (r ^ 2 + 1)) →
      Matrix (Fin 2) (Fin 2) ℂ) (hV : ∀ i, V i ∈ unitaryGroup (Fin 2) ℂ) :
    ‖∑ y, ∑ x, star ((permutationOperator (q := 2) π * productOperator V) y x) *
      determinantOperator (r := r) hn y x‖ ≤
      2 ^ (r ^ 10 * (r ^ 2 + 1)) *
        ((r : ℝ) ^ 5 * 2 ^ r * (r.factorial : ℝ) ^ (-(1 / 16 : ℝ))) := by
  have hK : 0 < r ^ 10 := pow_pos (by omega) _
  set F : ℝ := (r.factorial : ℝ) with hFdef
  have hF1 : 1 ≤ F := by
    rw [hFdef]
    exact_mod_cast Nat.factorial_pos r
  have hF0 : 0 < F := by linarith
  have hN : (0 : ℝ) < 2 ^ (r ^ 10 * (r ^ 2 + 1)) := by positivity
  have hF16 : F ^ (-(1 / 4 : ℝ)) ≤ F ^ (-(1 / 16 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hF1 (by norm_num)
  have h2r : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  have hr5 : (0 : ℝ) ≤ (r : ℝ) ^ 5 := by positivity
  set b := (movedSet π).card
  by_cases hb : (2 : ℝ) ^ b ≤ F ^ (1 / 4 : ℝ)
  · refine (norm_sum_star_permutation_mul_determinantOperator_le hn hK π V hV).trans ?_
    rw [sqrt_natCast_pow_ten]
    have hsq : Real.sqrt F = F ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow F
    have he : F ^ (1 / 4 : ℝ) / Real.sqrt F = F ^ (-(1 / 4 : ℝ)) := by
      rw [hsq, ← Real.rpow_sub hF0]
      norm_num
    calc (2 : ℝ) ^ b * (2 ^ (r ^ 10 * (r ^ 2 + 1)) * (r : ℝ) ^ 5 / Real.sqrt F) ≤
        F ^ (1 / 4 : ℝ) * (2 ^ (r ^ 10 * (r ^ 2 + 1)) * (r : ℝ) ^ 5 / Real.sqrt F) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
      _ = 2 ^ (r ^ 10 * (r ^ 2 + 1)) * ((r : ℝ) ^ 5 * (F ^ (1 / 4 : ℝ) / Real.sqrt F)) := by ring
      _ ≤ 2 ^ (r ^ 10 * (r ^ 2 + 1)) * ((r : ℝ) ^ 5 * (2 ^ r * F ^ (-(1 / 16 : ℝ)))) := by
          rw [he]
          gcongr
          calc F ^ (-(1 / 4 : ℝ)) ≤ F ^ (-(1 / 16 : ℝ)) := hF16
            _ ≤ 2 ^ r * F ^ (-(1 / 16 : ℝ)) :=
                le_mul_of_one_le_left (by positivity) h2r
      _ = _ := by ring
  · rw [not_le] at hb
    obtain ⟨S, -, hsep, hcard⟩ := exists_separatedSet π
    refine (norm_sum_star_permutation_mul_le hn π V hV hsep).trans ?_
    rw [frobeniusNorm_determinantOperator hr hn, div_self (by positivity), mul_one]
    have hfree := card_freeSet_add_le π hsep
    set s := S.card
    have hC : ((r ^ 10 * (2 * r).choose r : ℕ) : ℝ) ≤ (r : ℝ) ^ 10 * 4 ^ r := by
      have h4 : (2 * r).choose r ≤ 4 ^ r := by
        rw [← Nat.centralBinom_eq_two_mul_choose]
        exact Nat.centralBinom_le_four_pow r
      have : r ^ 10 * (2 * r).choose r ≤ r ^ 10 * 4 ^ r := Nat.mul_le_mul_left _ h4
      exact_mod_cast this
    have hsqC : Real.sqrt ((r ^ 10 * (2 * r).choose r : ℕ) : ℝ) ≤
        (r : ℝ) ^ 5 * 2 ^ r := by
      calc Real.sqrt ((r ^ 10 * (2 * r).choose r : ℕ) : ℝ) ≤
          Real.sqrt ((r : ℝ) ^ 10 * 4 ^ r) := Real.sqrt_le_sqrt hC
        _ = (r : ℝ) ^ 5 * 2 ^ r := by
            rw [show (r : ℝ) ^ 10 * 4 ^ r = ((r : ℝ) ^ 5 * 2 ^ r) ^ 2 by
              rw [mul_pow, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
              ring_nf, Real.sqrt_sq (by positivity)]
    have hsqf : Real.sqrt ((2 : ℝ) ^ (freeSet π S).card / 2 ^ (r ^ 10 * (r ^ 2 + 1))) ≤
        (1 / 2) ^ s := sqrt_two_pow_div_le hfree
    have hS : (1 / 2 : ℝ) ^ s ≤ F ^ (-(1 / 16 : ℝ)) := by
      have h3 : (2 : ℝ) ^ b ≤ (2 ^ s) ^ 3 := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h4 : F ^ (1 / 4 : ℝ) < (2 ^ s) ^ 3 := hb.trans_le h3
      have h5 : F ^ (1 / 12 : ℝ) < 2 ^ s := by
        have h6 := Real.rpow_lt_rpow (by positivity) h4 (by norm_num : (0 : ℝ) < 1 / 3)
        rw [← Real.rpow_mul hF0.le] at h6
        rw [show (1 / 4 : ℝ) * (1 / 3) = 1 / 12 by norm_num] at h6
        rwa [show ((2 : ℝ) ^ s) ^ 3 = ((2 : ℝ) ^ s) ^ ((3 : ℕ) : ℝ) by norm_cast,
          ← Real.rpow_mul (by positivity), show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
          Real.rpow_one] at h6
      have h7 : (1 / 2 : ℝ) ^ s ≤ F ^ (-(1 / 12 : ℝ)) := by
        rw [Real.rpow_neg hF0.le, _root_.one_div_pow, one_div]
        exact inv_anti₀ (by positivity) h5.le
      exact h7.trans (Real.rpow_le_rpow_of_exponent_le hF1 (by norm_num))
    calc (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) *
          (Real.sqrt ((r ^ 10 * (2 * r).choose r : ℕ) : ℝ) *
          Real.sqrt ((2 : ℝ) ^ (freeSet π S).card / 2 ^ (r ^ 10 * (r ^ 2 + 1)))) ≤
        2 ^ (r ^ 10 * (r ^ 2 + 1)) * (((r : ℝ) ^ 5 * 2 ^ r) * F ^ (-(1 / 16 : ℝ))) := by
          gcongr
          exact hsqf.trans hS
      _ = _ := by ring

theorem one_sub_le_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    5 / 6 ≤ 1 - (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) / (2 * ((r ^ 10 : ℕ) : ℝ)) := by
  have hM2 := sum_blockWeight_mul_amplitudeDeviation_sq_le r
  have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h8 : (256 : ℝ) ≤ (r : ℝ) ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 8
    norm_num at this
    linarith
  have hr2 : ((r : ℝ) + 1) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by nlinarith
  have h10 : 12 * (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 10 := by
    have := mul_le_mul_of_nonneg_left h8 (sq_nonneg (r : ℝ))
    nlinarith
  have hK : (0 : ℝ) < (r : ℝ) ^ 10 := by positivity
  push_cast
  have : (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) / (2 * (r : ℝ) ^ 10) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

theorem logarithmicCoefficientCost : Statements.LogarithmicCoefficientCost := by
  intro r hr
  have hn : r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1) := by ring
  refine ⟨determinantUnitary hn, determinantUnitary_mem_unitaryGroup hn,
    fun A => vonNeumannEntropy_choiVector_determinantUnitary_le hr hn A, ?_⟩
  intro m π c V hV hΦ
  have hK : 0 < r ^ 10 := pow_pos (by omega) _
  have hN : (0 : ℝ) < 2 ^ (r ^ 10 * (r ^ 2 + 1)) := by positivity
  have hsN : (0 : ℝ) < Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) := Real.sqrt_pos.mpr hN
  set F : ℝ := (r.factorial : ℝ) with hFdef
  have hF0 : 0 < F := by rw [hFdef]; exact_mod_cast Nat.factorial_pos r
  set δ : ℝ := (r : ℝ) ^ 5 * 2 ^ r * F ^ (-(1 / 16 : ℝ))
  set U := determinantUnitary (r := r) hn
  set W := determinantOperator (r := r) hn
  set Φ := ∑ j, c j • (permutationOperator (π j) * productOperator (V j))
  have hlow : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (5 / 6) ≤
      ‖∑ y, ∑ x, star (W y x) * U y x‖ := by
    rw [sum_star_determinantOperator_mul hn, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => Real.sqrt_nonneg _))]
    have h := sum_sqrt_meanSquare_ge (r := r) hK
    have h1 := one_sub_le_of_two_le hr
    have e : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) = 2 ^ (r ^ 10) * (2 ^ (r * r)) ^ (r ^ 10) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (2 ^ (r * r)) ^ (r ^ 10) * (5 / 6 : ℝ) ≤ (2 ^ (r * r)) ^ (r ^ 10) *
        (1 - (∑ X, blockWeight r X * amplitudeDeviation X ^ 2) / (2 * ((r ^ 10 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ _ := h
  have hUΦ : frobeniusNorm (U - Φ) ≤ Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) / 3 := by
    rw [div_le_iff₀ hsN] at hΦ
    linarith
  have hfW := frobeniusNorm_determinantOperator hr hn
  have hsub : ∑ y, ∑ x, star (W y x) * (U - Φ) y x =
      ∑ y, ∑ x, star (W y x) * U y x - ∑ y, ∑ x, star (W y x) * Φ y x := by
    simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hΦexp : ∑ y, ∑ x, star (W y x) * Φ y x = ∑ j, c j * ∑ y, ∑ x,
      star (W y x) * (permutationOperator (q := 2) (π j) * productOperator (V j)) y x := by
    simp only [Φ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun y _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun x _ => by ring
  have hterm : ∀ j, ‖∑ y, ∑ x, star (W y x) *
      (permutationOperator (q := 2) (π j) * productOperator (V j)) y x‖ ≤
      2 ^ (r ^ 10 * (r ^ 2 + 1)) * δ := by
    intro j
    rw [norm_sum_star_mul_comm]
    exact norm_term_le hr hn (π j) (V j) (hV j)
  have hΦb : ‖∑ y, ∑ x, star (W y x) * Φ y x‖ ≤
      (∑ j, ‖c j‖) * (2 ^ (r ^ 10 * (r ^ 2 + 1)) * δ) := by
    rw [hΦexp, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hterm j) (norm_nonneg _)
  have hCS : ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ ≤
      2 ^ (r ^ 10 * (r ^ 2 + 1)) / 3 := by
    refine (norm_sum_star_mul_le_frobeniusNorm W (U - Φ)).trans ?_
    rw [hfW]
    calc Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) * frobeniusNorm (U - Φ) ≤
        Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) * (Real.sqrt (2 ^ (r ^ 10 * (r ^ 2 + 1))) / 3) :=
          mul_le_mul_of_nonneg_left hUΦ hsN.le
      _ = _ := by
          rw [mul_div_assoc', Real.mul_self_sqrt hN.le]
  have htri : ‖∑ y, ∑ x, star (W y x) * U y x‖ ≤
      ‖∑ y, ∑ x, star (W y x) * (U - Φ) y x‖ + ‖∑ y, ∑ x, star (W y x) * Φ y x‖ := by
    have : ∑ y, ∑ x, star (W y x) * U y x = ∑ y, ∑ x, star (W y x) * (U - Φ) y x +
        ∑ y, ∑ x, star (W y x) * Φ y x := by rw [hsub]; ring
    rw [this]
    exact norm_add_le _ _
  have hkey : 1 / 2 ≤ δ * ∑ j, ‖c j‖ := by
    have h := hlow.trans (htri.trans (add_le_add hCS hΦb))
    have h' : (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (1 / 2) ≤
        (2 : ℝ) ^ (r ^ 10 * (r ^ 2 + 1)) * (δ * ∑ j, ‖c j‖) := by nlinarith
    exact le_of_mul_le_mul_left h' hN
  have hF16 : 0 < F ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos hF0 _
  have hinv : F ^ (-(1 / 16 : ℝ)) * F ^ (1 / 16 : ℝ) = 1 := by
    rw [Real.rpow_neg hF0.le, inv_mul_cancel₀ hF16.ne']
  have hmain : F ^ (1 / 16 : ℝ) ≤ 2 * ((r : ℝ) ^ 5 * 2 ^ r * ∑ j, ‖c j‖) := by
    set C := ∑ j, ‖c j‖
    have h := mul_le_mul_of_nonneg_right hkey (by positivity : (0 : ℝ) ≤ 2 * F ^ (1 / 16 : ℝ))
    calc F ^ (1 / 16 : ℝ) = 1 / 2 * (2 * F ^ (1 / 16 : ℝ)) := by ring
      _ ≤ (δ * C) * (2 * F ^ (1 / 16 : ℝ)) := h
      _ = 2 * ((r : ℝ) ^ 5 * 2 ^ r * C) * (F ^ (-(1 / 16 : ℝ)) * F ^ (1 / 16 : ℝ)) := by
          simp only [δ]
          ring
      _ = _ := by rw [hinv, mul_one]
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  rw [div_le_iff₀ (by positivity)]
  calc F ^ (1 / 16 : ℝ) ≤ 2 * ((r : ℝ) ^ 5 * 2 ^ r * ∑ j, ‖c j‖) := hmain
    _ = (∑ j, ‖c j‖) * (2 ^ (r + 1) * (r : ℝ) ^ 5) := by ring

end B0077

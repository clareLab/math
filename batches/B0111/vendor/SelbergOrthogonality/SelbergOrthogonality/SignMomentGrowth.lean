module

public import SelbergOrthogonality.SignBlockMoments
public import SelbergOrthogonality.DivisorBound

@[expose] public section

noncomputable section

open Finset Real Filter

namespace Selberg

theorem prime_factor_weight_growth {w η : ℝ} (hw : 1 ≤ w) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≠ 0 → w^n.primeFactors.card ≤ C * (n:ℝ)^η := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop w)
  let c (p : ℕ) : ℝ := if p < P then w else 1
  have hc (p : ℕ) : 1 ≤ c p := by by_cases h : p < P <;> simp [c, h, hw]
  have hc' (p : ℕ) : 0 < c p := zero_lt_one.trans_le (hc p)
  refine ⟨∏ p ∈ range P, c p, prod_pos (fun p _ => hc' p), fun n hn => ?_⟩
  have hloc (p : ℕ) (hp : p ∈ n.primeFactors) :
      w ≤ c p * (↑(p^n.factorization p : ℕ):ℝ)^η := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpow : p ≤ p^n.factorization p := Nat.le_self_pow
      (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])) _
    have hp1 : 1 ≤ ((p^n.factorization p : ℕ):ℝ) := by exact_mod_cast hpr.one_le.trans hpow
    by_cases ht : p < P
    · simp only [c, ite_eq_left ht]
      exact le_mul_of_one_le_right (zero_le_one.trans hw) (one_le_rpow hp1 hη.le)
    · dsimp only [c]
      rw [ite_eq_right ht, one_mul]
      exact (hP p (le_of_not_gt ht)).trans (rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast hpow) hη.le)
  calc
    _ = ∏ p ∈ n.primeFactors, w := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, c p * (↑(p^n.factorization p : ℕ):ℝ)^η :=
      prod_le_prod₀ (fun _ _ => zero_le_one.trans hw) hloc
    _ = (∏ p ∈ n.primeFactors, c p) * (n:ℝ)^η := by
      rw [prod_mul_distrib, finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _) _,
        ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have he : ∏ p ∈ n.primeFactors ∩ range P, c p = ∏ p ∈ n.primeFactors, c p := by
        apply prod_subset inter_subset_left
        intro p hp hp'
        have ht : ¬p < P := fun h => hp' (mem_inter.mpr ⟨hp, mem_range.mpr h⟩)
        simp [c, ht]
      rw [← he]
      exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right
        (fun p _ => (hc' p).le) (fun p _ _ => hc p)

private theorem bound_log_block {η : ℝ} (hη : 0 < η) {M : ℕ} (hM : 0 < M) :
    3 + log (2*(M:ℝ)) ≤ (3 + 2^η/η) * (M:ℝ)^η := by
  have h := log_le_rpow_div (by positivity : 0 ≤ 2*(M:ℝ)) hη
  rw [mul_rpow zero_le_two (Nat.cast_nonneg _), mul_div_right_comm] at h
  have hm : 1 ≤ (M:ℝ)^η := one_le_rpow (by exact_mod_cast hM) hη.le
  rw [add_mul]
  linarith

theorem signedInterval_moment_growth {k : ℕ} (hk : 0 < k) {η A : ℝ}
    (hη : 0 < η) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M X H N : ℕ), 0 < M → M ≤ X → X+H ≤ 2*M → 2*M < N →
      ∀ a : ℕ → ℂ, (∀ n ∈ Ico X (X+H), ‖a n‖ ≤ A*(M:ℝ)^(η/2)) →
      (∑ ε : SignCube N,
        ‖∑ n ∈ Ico X (X+H), cubeCharacter (primeMask N (squarefreeKernel n)) ε • a n‖^(2*k)) /
          (2:ℝ)^N ≤ (C * ((M:ℝ)^η)^2 * H)^k := by
  have hδ : 0 < η/2 := half_pos hη
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨D,hD,hD'⟩ := prime_factor_weight_growth
    (show 1 ≤ 2*(k:ℝ)-1 by linarith) hδ
  let G : ℝ := 3 + 2^(η/2)/(η/2)
  refine ⟨A^2 * (D * 2^(η/2)) * G, by dsimp [G]; positivity, ?_⟩
  intro M X H N hM hMX hXH hN a ha
  have hH : H ≤ M := by omega
  have hMR : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hHR : (H:ℝ) ≤ M := Nat.cast_le.mpr hH
  have hlog : 0 ≤ 1 + log (2*(M:ℝ)) := by
    apply add_nonneg (by norm_num)
    apply log_nonneg
    have h : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  have hmass : 2*(H:ℝ) + H^2/(2*M)*(1 + log (2*(M:ℝ))) ≤
      G * (M:ℝ)^(η/2) * H := by
    have hquad : (H:ℝ)^2/(2*M) ≤ H := by
      apply (div_le_iff₀ (by positivity)).2
      have he := mul_le_mul_of_nonneg_left hHR (Nat.cast_nonneg H : (0:ℝ) ≤ H)
      nlinarith [mul_nonneg (Nat.cast_nonneg H : (0:ℝ) ≤ H) hMR.le]
    calc
      _ ≤ 2*(H:ℝ) + H*(1 + log (2*(M:ℝ))) :=
        add_le_add_right (mul_le_mul_of_nonneg_right hquad hlog) _
      _ = (3 + log (2*(M:ℝ))) * H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (bound_log_block hδ hM) (Nat.cast_nonneg H)
  have hW (s : ℕ) (hs : s ∈ Icc 1 (2*M)) :
      (2*(k:ℝ)-1)^s.primeFactors.card ≤ (D*2^(η/2)) * (M:ℝ)^(η/2) := by
    have he : (s:ℝ)^(η/2) ≤ (2*(M:ℝ))^(η/2) :=
      rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (mem_Icc.mp hs).2) hδ.le
    rw [mul_rpow zero_le_two hMR.le] at he
    exact (hD' s (Nat.ne_of_gt (mem_Icc.mp hs).1)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he hD.le)
  refine (signedInterval_moment hk hM hMX hXH hN a (by positivity) ha hW).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  apply (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq
  rw [show ((M:ℝ)^η)^2 = ((M:ℝ)^(η/2))^4 by
    rw [← rpow_mul_natCast hMR.le, ← rpow_mul_natCast hMR.le]
    congr 1
    push_cast
    ring]
  ring

end Selberg

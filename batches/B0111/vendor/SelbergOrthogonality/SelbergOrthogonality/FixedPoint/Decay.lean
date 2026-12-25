module

public import SelbergOrthogonality.FixedPoint.Identity

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace Selberg.FixedPoint

theorem mloc_le_pow {C C0 θ : ℝ} {L p k : ℕ} (h1 : L ≤ p → C * log p ^ (-3 : ℝ) ≤ p)
    (h2 : L ≤ p → 0 ≤ C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ∧
      C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ≤ p) :
    mloc C C0 θ L p k ≤ (p : ℝ) ^ k := by
  unfold mloc
  split_ifs with hpL hk
  · positivity
  · subst hk
    rw [pow_one]
    exact h1 (not_lt.mp hpL)
  · exact pow_le_pow_left₀ (h2 (not_lt.mp hpL)).1 (h2 (not_lt.mp hpL)).2 k

theorem maj_le_self {C C0 θ : ℝ} {L n : ℕ} (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → L ≤ p → C * log p ^ (-3 : ℝ) ≤ p ∧
      0 ≤ C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ∧ C * (1 + log p) ^ C0 * (p : ℝ) ^ θ ≤ p) :
    maj C C0 θ L n ≤ n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hpow : (n : ℝ) ^ (-θ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hprod : mstar C C0 θ L n ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    unfold mstar
    refine Finset.prod_le_prod₀ (fun p _ => mloc_nonneg hC p _) fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact mloc_le_pow (fun hL => (h p hpp hL).1) (fun hL => (h p hpp hL).2)
  have heq : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = n := by
    have e := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at e
    exact_mod_cast e
  unfold maj
  rw [heq] at hprod
  calc (n : ℝ) ^ (-θ) * mstar C C0 θ L n ≤ 1 * n :=
        mul_le_mul hpow hprod (mstar_nonneg hC n) zero_le_one
    _ = n := one_mul _

theorem maj_cond_eventually {C C0 θ : ℝ} (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hθ1 : θ < 1) :
    ∃ X₂ : ℝ, ∀ x : ℝ, X₂ ≤ x → C * log x ^ (-3 : ℝ) ≤ x ∧
      0 ≤ C * (1 + log x) ^ C0 * x ^ θ ∧ C * (1 + log x) ^ C0 * x ^ θ ≤ x := by
  have hK : 0 < C * (2 : ℝ) ^ C0 + 1 := by positivity
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (eventually_log_pow_small (r := C0) (by linarith : 0 < 1 - θ)
      (one_div_pos.mpr hK))
  refine ⟨max X₀ (max 3 (C + 1)), fun x hx => ?_⟩
  have hxX : X₀ ≤ x := (le_max_left _ _).trans hx
  have hx3 : 3 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxC : C + 1 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hl1 : 1 ≤ log x := by
    rw [le_log_iff_exp_le hx0]
    exact (exp_one_lt_d9.le.trans (by norm_num)).trans hx3
  have hl0 : 0 < log x := by linarith
  have hA : 0 ≤ (1 + log x) ^ C0 := rpow_nonneg (by linarith) _
  refine ⟨?_, by positivity, ?_⟩
  · have : log x ^ (-3 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl1 (by norm_num)
    calc C * log x ^ (-3 : ℝ) ≤ C * 1 := mul_le_mul_of_nonneg_left this hC
      _ ≤ x := by linarith
  · have h1 : (1 + log x) ^ C0 ≤ (2 : ℝ) ^ C0 * log x ^ C0 := by
      rw [← mul_rpow (by norm_num) hl0.le]
      exact rpow_le_rpow (by linarith) (by linarith) hC0
    have h2 : x ^ θ = x * x ^ (-(1 - θ)) := by
      conv_lhs => rw [show θ = 1 + -(1 - θ) by ring]
      rw [rpow_add hx0, rpow_one]
    have hs := hX₀ x hxX
    have hB : 0 ≤ x ^ (-(1 - θ)) * log x ^ C0 := by positivity
    calc C * (1 + log x) ^ C0 * x ^ θ ≤ C * ((2 : ℝ) ^ C0 * log x ^ C0) * x ^ θ := by
          gcongr
      _ = (C * (2 : ℝ) ^ C0) * x * (x ^ (-(1 - θ)) * log x ^ C0) := by rw [h2]; ring
      _ ≤ (C * (2 : ℝ) ^ C0) * x * (1 / (C * (2 : ℝ) ^ C0 + 1)) := by
          apply mul_le_mul_of_nonneg_left hs
          positivity
      _ ≤ x := by
          rw [mul_one_div, div_le_iff₀ hK]
          nlinarith [mul_nonneg (mul_nonneg hC (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) C0)) hx0.le]

theorem term_bound {A B f : ℕ → ℂ} {CA Cf : ℝ} (hA : ∀ m, ‖A m‖ ≤ CA * m) (hB : ∀ n, ‖B n‖ ≤ n)
    (hf : ∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) (m n : ℕ) :
    ‖A m * B n * f (m * n)‖ ≤ CA * Cf * (1 / (m : ℝ) ^ 3 * (1 / (n : ℝ) ^ 3)) := by
  have hCA : 0 ≤ CA := by
    have := hA 1
    simp only [Nat.cast_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have hCf : 0 ≤ Cf := by
    have := hf 0
    simpa using this
  rw [norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ‖A 0‖ = 0 := le_antisymm (by simpa using hA 0) (norm_nonneg _)
    rw [h0]
    simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ‖B 0‖ = 0 := le_antisymm (by simpa using hB 0) (norm_nonneg _)
    rw [h0]
    simp
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (0 : ℝ) < ((m * n : ℕ) : ℝ) ^ 4 := by positivity
  have hfk : ‖f (m * n)‖ ≤ Cf / ((m * n : ℕ) : ℝ) ^ 4 := by
    rw [le_div_iff₀ hk, mul_comm]
    exact hf _
  calc ‖A m‖ * ‖B n‖ * ‖f (m * n)‖ ≤ (CA * m) * n * (Cf / ((m * n : ℕ) : ℝ) ^ 4) := by
        gcongr
        · exact hA m
        · exact hB n
    _ = CA * Cf * (1 / (m : ℝ) ^ 3 * (1 / (n : ℝ) ^ 3)) := by
        push_cast
        field_simp

theorem summable_inv_cube : Summable fun n : ℕ => 1 / (n : ℝ) ^ 3 :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

theorem conv_summable {A B f : ℕ → ℂ} {CA Cf : ℝ} (hA : ∀ m, ‖A m‖ ≤ CA * m)
    (hB : ∀ n, ‖B n‖ ≤ n) (hf : ∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) :
    Summable fun q : ℕ × ℕ => ‖A q.1 * B q.2 * f (q.1 * q.2)‖ := by
  have hs := (summable_inv_cube.mul_of_nonneg summable_inv_cube (fun n => by positivity)
    (fun n => by positivity)).mul_left (CA * Cf)
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun q => term_bound hA hB hf q.1 q.2) hs

theorem G_summable {A f : ℕ → ℂ} {CA Cf : ℝ} (hA : ∀ m, ‖A m‖ ≤ CA * m)
    (hf : ∀ k : ℕ, (k : ℝ) ^ 4 * ‖f k‖ ≤ Cf) :
    Summable fun p => ‖∑' m, A m * f (m * p)‖ := by
  set Z := ∑' m : ℕ, 1 / (m : ℝ) ^ 3
  have hB : ∀ n : ℕ, ‖(if n = 0 then (0 : ℂ) else 1)‖ ≤ n := fun n => by
    split_ifs with h
    · simp
    · rw [norm_one]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have key : ∀ p : ℕ, 1 ≤ p → ∀ m : ℕ, ‖A m * f (m * p)‖ ≤
      CA * Cf * (1 / (m : ℝ) ^ 3 * (1 / (p : ℝ) ^ 3)) := by
    intro p hp m
    have h := term_bound hA hB hf m p
    have hp0 : p ≠ 0 := by omega
    simpa [hp0] using h
  have hs : ∀ p : ℕ, 1 ≤ p → Summable fun m => ‖A m * f (m * p)‖ := fun p hp =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (key p hp)
      ((summable_inv_cube.mul_right _).mul_left _)
  have hb : ∀ p : ℕ, ‖∑' m, A m * f (m * (p + 1))‖ ≤ CA * Cf * Z * (1 / ((p + 1 : ℕ) : ℝ) ^ 3) := by
    intro p
    refine (norm_tsum_le_tsum_norm (hs (p + 1) (by omega))).trans ?_
    refine ((hs (p + 1) (by omega)).tsum_le_tsum (key (p + 1) (by omega))
      ((summable_inv_cube.mul_right _).mul_left _)).trans (le_of_eq ?_)
    rw [tsum_mul_left, tsum_mul_right]
    ring
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb ?_
  exact ((summable_nat_add_iff 1).mpr summable_inv_cube).mul_left _

theorem mom_summable {ι : Type*} {idx : ℕ → ι} {v : ℕ → ℝ} {L : ℕ}
    (hv : ∀ p, p.Prime → L ≤ p → 0 ≤ v p ∧ v p ≤ 1) {G : ℕ → ℂ}
    (hG : Summable fun p => ‖G p‖) : Summable fun I => ‖momA idx v L G I‖ := by
  set h : ℕ × ι → ℝ := fun q => if q.1.Prime ∧ L ≤ q.1 ∧ idx q.1 = q.2 then ‖G q.1‖ else 0
  have h0 : 0 ≤ h := fun q => by
    simp only [h]
    split_ifs <;> simp
  have hfib : ∀ p, Summable fun I => h (p, I) := fun p =>
    summable_of_ne_finset_zero (s := {idx p}) fun I hI => by
      simp only [h]
      rw [ite_eq_right_iff]
      intro hc
      exact absurd (mem_singleton.mpr hc.2.2.symm) hI
  have hfs : ∀ p, ∑' I, h (p, I) ≤ ‖G p‖ := fun p => by
    rw [tsum_eq_sum (s := {idx p}) fun I hI => by
      simp only [h]
      rw [ite_eq_right_iff]
      intro hc
      exact absurd (mem_singleton.mpr hc.2.2.symm) hI]
    rw [sum_singleton]
    simp only [h]
    split_ifs <;> simp
  have hsum : Summable h := (summable_prod_of_nonneg h0).mpr
    ⟨hfib, Summable.of_nonneg_of_le (fun p => tsum_nonneg fun I => h0 (p, I)) hfs hG⟩
  have hsum' : Summable (h ∘ Equiv.prodComm ι ℕ) := (Equiv.prodComm ι ℕ).summable_iff.mpr hsum
  have h0' : 0 ≤ h ∘ Equiv.prodComm ι ℕ := fun q => h0 _
  have hI := ((summable_prod_of_nonneg h0').mp hsum').2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun I => ?_) hI
  refine (pi_norm_le_iff_of_nonneg (tsum_nonneg fun p => h0 (p, I))).mpr fun r => ?_
  have hs := summable_mom_term (idx := idx) hv hG I r
  change ‖∑' p, _‖ ≤ _
  refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
  refine hs.norm.tsum_le_tsum (fun p => ?_)
    (((summable_prod_of_nonneg h0').mp hsum').1 I)
  change _ ≤ h (p, I)
  simp only [h]
  split_ifs with hc
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hv p hc.1 hc.2.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (hv p hc.1 hc.2.1).1 (hv p hc.1 hc.2.1).2)
  · simp

end Selberg.FixedPoint

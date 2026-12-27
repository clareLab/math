module

public import B0150.FixedBasis.Adaptive
public import B0150.Entropy.Binary
public import B0150.Entropy.Shannon

@[expose] public section

namespace B0150

open B0077 Finset Matrix Real

theorem sum_norm_sq_star_mul_add {b : Fin 2 → Fin 2 → ℂ}
    (hb : ∀ k l, star (b k) ⬝ᵥ b l = if k = l then 1 else 0) (z w : ℂ) :
    ∑ k, ‖star (b k 0) * z + star (b k 1) * w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have h00 := sum_mul_star_of_orthonormal hb 0 0
  have h01 := sum_mul_star_of_orthonormal hb 0 1
  have h10 := sum_mul_star_of_orthonormal hb 1 0
  have h11 := sum_mul_star_of_orthonormal hb 1 1
  rw [Fin.sum_univ_two, ite_eq_left rfl] at h00
  rw [Fin.sum_univ_two, ite_eq_left rfl] at h11
  rw [Fin.sum_univ_two, ite_eq_right (show ¬(0 : Fin 2) = 1 by decide)] at h01
  rw [Fin.sum_univ_two, ite_eq_right (show ¬(1 : Fin 2) = 0 by decide)] at h10
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_add]
  simp only [← star_mul_self_eq]
  rw [Fin.sum_univ_two]
  simp only [star_add, star_mul', star_star]
  linear_combination (star z * z) * h00 + (star z * w) * h01 + (star w * z) * h10 +
    (star w * w) * h11

theorem log_two_le_sum_negMulLog_add_sum_negMulLog {b : Fin 2 → Fin 2 → ℂ}
    (hb : ∀ k l, star (b k) ⬝ᵥ b l = if k = l then 1 else 0) :
    log 2 ≤ ∑ k, negMulLog (‖b k 0‖ ^ 2) +
      ∑ k, negMulLog (‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (star (b k 0) + star (b k 1))‖ ^ 2) := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
  have s1 : ‖b 0 0‖ ^ 2 + ‖b 1 0‖ ^ 2 = 1 := by
    have := sum_norm_sq_star_mul_add hb 1 0
    simpa [Fin.sum_univ_two] using this
  have e : ∀ k, ‖c * (star (b k 0) + star (b k 1))‖ ^ 2 = ‖b k 0 + b k 1‖ ^ 2 / 2 :=
    fun k => by
      rw [norm_mul, mul_pow, hc, norm_inv_sqrt_two_sq, ← star_add, norm_star]
      ring
  have e' : ∀ k, ‖c * (star (b k 0) + star (b k 1))‖ =
      ‖star (b k 0) * c + star (b k 1) * c‖ := fun k => by
    congr 1
    ring
  have s2 : ‖b 0 0 + b 0 1‖ ^ 2 / 2 + ‖b 1 0 + b 1 1‖ ^ 2 / 2 = 1 := by
    have := sum_norm_sq_star_mul_add hb c c
    rw [Fin.sum_univ_two, hc, norm_inv_sqrt_two_sq, ← hc] at this
    rw [← e 0, ← e 1, e' 0, e' 1, this]
    norm_num
  have hr : ‖b 0 0‖ ^ 2 + ‖b 0 1‖ ^ 2 = 1 := by
    have := hb 0 0
    rw [star_dotProduct_self_eq, ite_eq_left rfl, ← Complex.ofReal_one] at this
    simpa [Fin.sum_univ_two] using Complex.ofReal_injective this
  simp only [e, Fin.sum_univ_two]
  rw [show ‖b 1 0‖ ^ 2 = 1 - ‖b 0 0‖ ^ 2 by linarith,
    show ‖b 1 0 + b 1 1‖ ^ 2 / 2 = 1 - ‖b 0 0 + b 0 1‖ ^ 2 / 2 by linarith,
    ← binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact log_two_le_binEntropy_add_binEntropy hr

theorem half_mul_le_shannonEntropy (n : ℕ) (b : Fin (n + 1) → Fin 2 → Fin 2 → ℂ)
    (hb : ∀ i k l, star (b i k) ⬝ᵥ b i l = if k = l then 1 else 0) :
    (n : ℝ) / 2 ≤ shannonEntropy (fun x : Fin (n + 1) → Fin 2 =>
      ‖star (productVector (D := fun _ => 2) (fun i => b i (x i))) ⬝ᵥ
        controlledHadamardState n‖ ^ 2) := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
  set P : Fin n → Fin 2 → ℝ := fun j k => ‖b j.succ k 0‖ ^ 2 with hPdef
  set Q : Fin n → Fin 2 → ℝ :=
    fun j k => ‖c * (star (b j.succ k 0) + star (b j.succ k 1))‖ ^ 2 with hQdef
  set p : (Fin (n + 1) → Fin 2) → ℝ := fun x =>
    ‖star (productVector (D := fun _ => 2) (fun i => b i (x i))) ⬝ᵥ
      controlledHadamardState n‖ ^ 2 with hp
  have hcoef : ∀ (a : Fin 2) (y : Fin n → Fin 2), p (Fin.cons a y) = 2⁻¹ *
      ‖star (b 0 a 0) * ∏ j, star (b j.succ (y j) 0) +
        star (b 0 a 1) * ∏ j, (c * (star (b j.succ (y j) 0) + star (b j.succ (y j) 1)))‖ ^ 2 := by
    intro a y
    simp only [hp]
    rw [star_productVector_dotProduct_controlledHadamardState]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← hc, ← mul_add, norm_mul, mul_pow, hc, norm_inv_sqrt_two_sq]
  have hμ : ∀ y : Fin n → Fin 2,
      ∑ a, p (Fin.cons a y) = 2⁻¹ * (∏ j, P j (y j) + ∏ j, Q j (y j)) := by
    intro y
    simp only [hcoef, ← Finset.mul_sum]
    rw [sum_norm_sq_star_mul_add (hb 0)]
    simp only [hPdef, hQdef, norm_prod, ← Finset.prod_pow, norm_star]
  have hsplit : ∑ x, negMulLog (p x) =
      ∑ y : Fin n → Fin 2, ∑ a : Fin 2, negMulLog (p (Fin.cons a y)) := by
    rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have h1 : ∀ y : Fin n → Fin 2,
      negMulLog (∑ a, p (Fin.cons a y)) ≤ ∑ a, negMulLog (p (Fin.cons a y)) := fun y => by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    exact negMulLog_add_le (sq_nonneg _) (sq_nonneg _)
  have h2 : ∀ y : Fin n → Fin 2,
      2⁻¹ * (negMulLog (∏ j, P j (y j)) + negMulLog (∏ j, Q j (y j))) ≤
        negMulLog (2⁻¹ * (∏ j, P j (y j) + ∏ j, Q j (y j))) := fun y => by
    have hP0 : (0 : ℝ) ≤ ∏ j, P j (y j) := prod_nonneg fun j _ => by
      simp only [hPdef]
      positivity
    have hQ0 : (0 : ℝ) ≤ ∏ j, Q j (y j) := prod_nonneg fun j _ => by
      simp only [hQdef]
      positivity
    have h := concaveOn_negMulLog.2 (Set.mem_Ici.mpr hP0) (Set.mem_Ici.mpr hQ0)
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    simp only [smul_eq_mul, ← mul_add] at h
    exact h
  have hP1 : ∀ j, ∑ k, P j k = 1 := fun j => by
    have := sum_norm_sq_star_mul_add (hb j.succ) 1 0
    simpa [hPdef] using this
  have hQ1 : ∀ j, ∑ k, Q j k = 1 := fun j => by
    have := sum_norm_sq_star_mul_add (hb j.succ) c c
    have e : ∀ k, Q j k = ‖star (b j.succ k 0) * c + star (b j.succ k 1) * c‖ ^ 2 :=
      fun k => by
        simp only [hQdef]
        congr 2
        ring
    rw [Finset.sum_congr rfl fun k _ => e k, this, hc, norm_inv_sqrt_two_sq]
    norm_num
  have hl : 0 < log 2 := log_pos one_lt_two
  simp only [shannonEntropy]
  rw [← Finset.sum_div, le_div_iff₀ hl, hsplit]
  calc (n : ℝ) / 2 * log 2 = 2⁻¹ * ∑ _j : Fin n, log 2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ 2⁻¹ * ∑ j, (∑ k, negMulLog (P j k) + ∑ k, negMulLog (Q j k)) := by
        gcongr with j
        exact log_two_le_sum_negMulLog_add_sum_negMulLog (hb j.succ)
    _ = ∑ y : Fin n → Fin 2,
          2⁻¹ * (negMulLog (∏ j, P j (y j)) + negMulLog (∏ j, Q j (y j))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          sum_negMulLog_prod P hP1, sum_negMulLog_prod Q hQ1]
    _ ≤ ∑ y : Fin n → Fin 2, negMulLog (∑ a, p (Fin.cons a y)) :=
        sum_le_sum fun y _ => (h2 y).trans_eq (by rw [hμ y])
    _ ≤ _ := sum_le_sum fun y _ => h1 y

theorem fixedLocalBasesEntropy : Statements.FixedLocalBasesEntropy := fun n =>
  ⟨star_controlledHadamardState_dotProduct_self n,
    vonNeumannEntropy_reducedState_controlledHadamardState_le n,
    ⟨controlledHadamardBasis_orthonormal n,
      norm_sq_star_productVector_controlledHadamardBasis_dotProduct n,
      shannonEntropy_controlledHadamardBasis n⟩,
    fun b hb => half_mul_le_shannonEntropy n b hb⟩

end B0150

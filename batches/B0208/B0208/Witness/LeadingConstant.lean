module

public import B0208.Witness.Tolerance

@[expose] public section

namespace B0208

open Finset Matrix Equiv B0077 B0208
open scoped ComplexOrder

def signedPermutationMatrix (a b s : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = a ∧ j = b then 1 else if i ≠ a ∧ j ≠ b then (if s = 0 then 1 else -1) else 0

theorem signedPermutationMatrix_mem_unitaryGroup (a b s : Fin 2) :
    signedPermutationMatrix a b s ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, signedPermutationMatrix]

theorem sum_signedPermutationMatrix (a b i j : Fin 2) :
    ∑ s, signedPermutationMatrix a b s i j = if i = a ∧ j = b then 2 else 0 := by
  rw [Fin.sum_univ_two]
  by_cases h1 : i = a ∧ j = b
  · simp only [signedPermutationMatrix, h1, and_self, ↓reduceIte]
    norm_num
  · by_cases h2 : i ≠ a ∧ j ≠ b
    · simp [signedPermutationMatrix, h2.1, h2.2]
    · simp [signedPermutationMatrix, h1, h2]

theorem sum_prod_signedPermutationMatrix {n : ℕ} (y x y' x' : Fin n → Fin 2) :
    ∑ s : Fin n → Fin 2, ∏ q, signedPermutationMatrix (y q) (x q) (s q) (y' q) (x' q) =
      if y' = y ∧ x' = x then 2 ^ n else 0 := by
  rw [← Fintype.prod_sum (fun q s => signedPermutationMatrix (y q) (x q) s (y' q) (x' q))]
  simp only [sum_signedPermutationMatrix]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · obtain ⟨q, hq⟩ : ∃ q, ¬ (y' q = y q ∧ x' q = x q) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h ⟨funext fun q => (hc q).1, funext fun q => (hc q).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ q) (ite_eq_right_iff.mpr fun h => absurd h hq)

theorem exists_sum_smul_productOperator_eq {n : ℕ}
    (X : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (V : Fin m → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j i, V j i ∈ unitaryGroup (Fin 2) ℂ) ∧ X = ∑ j, c j • productOperator (V j) := by
  let e := Fintype.equivFin ((Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2))
  refine ⟨_, fun j => X (e.symm j).1 (e.symm j).2.1 / 2 ^ n,
    fun j q => signedPermutationMatrix ((e.symm j).1 q) ((e.symm j).2.1 q) ((e.symm j).2.2 q),
    fun j i => signedPermutationMatrix_mem_unitaryGroup _ _ _, ?_⟩
  have hX : X = ∑ t : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2),
      (X t.1 t.2.1 / 2 ^ n) •
        productOperator fun q => signedPermutationMatrix (t.1 q) (t.2.1 q) (t.2.2 q) := by
    ext y' x'
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, productOperator,
      Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_prod_signedPermutationMatrix]
    rw [Finset.sum_eq_single y' (fun y _ hy => Finset.sum_eq_zero fun x _ => by
        simp [Ne.symm hy]) (by simp),
      Finset.sum_eq_single x' (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
    simp only [and_self, ↓reduceIte]
    field_simp
  exact hX.trans (e.symm.sum_comp _).symm

theorem logb_natCast_le_self (r : ℕ) : Real.logb 2 r ≤ r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · have h1 : ((r : ℕ) : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by exact_mod_cast h) h1
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one] at h2
    exact h2

theorem logb_sum_norm_ge_of_ge {r : ℕ} (hr : 2 ≤ r) {ε S : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hS : (1 - ε) / 2 * Real.sqrt r.factorial / ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) ≤ S) :
    Real.logb 2 r.factorial / 2 - (Real.logb 2 (2 / (1 - ε)) + 6) * r ≤ Real.logb 2 S := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hF : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hsF : 0 < Real.sqrt r.factorial := Real.sqrt_pos.mpr hF
  have hq : (0 : ℝ) < (9 / 8 : ℝ) ^ ((r : ℝ) / 4) := by positivity
  have he : 0 < (1 - ε) / 2 := by linarith
  have hA : 0 < (1 - ε) / 2 * Real.sqrt r.factorial / ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) :=
    by positivity
  have hinv : (1 - ε) / 2 = (2 / (1 - ε))⁻¹ := by rw [inv_div]
  have hlogA : Real.logb 2 ((1 - ε) / 2 * Real.sqrt r.factorial /
      ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4))) = -Real.logb 2 (2 / (1 - ε)) +
        1 / 2 * Real.logb 2 r.factorial - (5 * Real.logb 2 r + (r : ℝ) / 4 *
          Real.logb 2 (9 / 8)) := by
    rw [Real.logb_div (mul_pos he hsF).ne' (by positivity), Real.logb_mul he.ne' hsF.ne',
      Real.logb_mul (by positivity) hq.ne', Real.logb_pow,
      Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 9 / 8), Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos hF, hinv, Real.logb_inv]
    push_cast
    ring
  refine le_trans ?_ (Real.logb_le_logb_of_le one_lt_two hA hS)
  rw [hlogA]
  have hL : 0 ≤ Real.logb 2 (2 / (1 - ε)) := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hlr := logb_natCast_le_self r
  have h98 : Real.logb 2 (9 / 8) ≤ 1 := by
    rw [← Real.logb_self_eq_one (b := 2) one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two (by norm_num) (by norm_num)
  have h98' : 0 ≤ Real.logb 2 (9 / 8) := Real.logb_nonneg one_lt_two (by norm_num)
  have h1 : Real.logb 2 (2 / (1 - ε)) ≤ Real.logb 2 (2 / (1 - ε)) * r := by nlinarith
  have h2 : (r : ℝ) / 4 * Real.logb 2 (9 / 8) ≤ r := by nlinarith
  nlinarith

theorem logb_sum_norm_determinantOperator {r : ℕ} (hr : 2 ≤ r) {m : ℕ} (c : Fin m → ℂ)
    (hm : (m : ℝ) = (r : ℝ) ^ 10 * r.factorial)
    (hc : ∀ j, ‖c j‖ = 1 / ((r : ℝ) ^ 5 * Real.sqrt r.factorial)) {C : ℝ} (hC : 6 ≤ C) :
    Real.logb 2 (∑ j, ‖c j‖) ≤ Real.logb 2 r.factorial / 2 + C * r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hF : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hsF : 0 < Real.sqrt r.factorial := Real.sqrt_pos.mpr hF
  have hsum : ∑ j, ‖c j‖ = (r : ℝ) ^ 5 * Real.sqrt r.factorial := by
    rw [Finset.sum_congr rfl fun j _ => hc j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm]
    have hs := Real.mul_self_sqrt hF.le
    have hne : (r : ℝ) ^ 5 * Real.sqrt r.factorial ≠ 0 := by positivity
    have e : (r : ℝ) ^ 10 * r.factorial =
        ((r : ℝ) ^ 5 * Real.sqrt r.factorial) * ((r : ℝ) ^ 5 * Real.sqrt r.factorial) := by
      rw [show ((r : ℝ) ^ 5 * Real.sqrt r.factorial) * ((r : ℝ) ^ 5 * Real.sqrt r.factorial) =
        (r : ℝ) ^ 10 * (Real.sqrt r.factorial * Real.sqrt r.factorial) by ring, hs]
    rw [e, mul_one_div, mul_self_div_self]
  rw [hsum, Real.logb_mul (by positivity) hsF.ne', Real.logb_pow, Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos hF]
  have hlr := logb_natCast_le_self r
  nlinarith

theorem squareRootFactorialEveryTolerance : Statements.SquareRootFactorialEveryTolerance := by
  have hn : ∀ r : ℕ, r ^ 10 * (r * r) + r ^ 10 = r ^ 10 * (r ^ 2 + 1) := fun r => by ring
  refine ⟨fun r => determinantUnitary (hn r), fun r => determinantUnitary_mem_unitaryGroup (hn r),
    fun r hr A => vonNeumannEntropy_choiVector_determinantUnitary_le hr (hn r) A, fun r hr => ?_,
    fun r hr m π c G hG => coefficient_sum_ge hr (hn r) π c hG le_rfl, ?_⟩
  · obtain ⟨c, V, hV, hc, hW⟩ := determinantOperator_eq_sum_productOperator (hn r)
    refine ⟨c, V, hV, hc, ?_⟩
    rw [← hW]
    exact frobeniusNorm_determinantUnitary_sub_le hr (hn r)
  intro ε hε0 hε1
  set δ := min ε (1 - ε) with hδdef
  have hδ0 : 0 < δ := lt_min hε0 (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 - ε := min_le_right _ _
  obtain ⟨r₀, hr₀⟩ := exists_nat_gt (2 / δ)
  have hsmall : ∀ r : ℕ, 2 ≤ r → r₀ ≤ r → ((r : ℝ) + 1) / (r : ℝ) ^ 5 ≤ δ := by
    intro r hr hr0
    have hx : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have hx0 : (r₀ : ℝ) ≤ r := by exact_mod_cast hr0
    have hr5 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 : ((r : ℝ) + 1) / (r : ℝ) ^ 5 ≤ 2 / r := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 2 / (r : ℝ) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hδ0).mp hr₀
      nlinarith
    linarith
  choose m c V hV hX using fun r => exists_sum_smul_productOperator_eq (determinantUnitary (hn r))
  set C₁ := Real.logb 2 (2 / (1 - ε)) + 6
  set T : ℕ → ℝ := fun s => |Real.logb 2 s.factorial / 2 - Real.logb 2 (1 - ε)| +
    |Real.logb 2 (∑ j, ‖c s j‖)|
  have hT0 : ∀ s, 0 ≤ T s := fun s => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hL : 0 ≤ Real.logb 2 (2 / (1 - ε)) := by
    refine Real.logb_nonneg one_lt_two ?_
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine ⟨C₁ + ∑ s ∈ Finset.range r₀, T s, fun r hr => ?_⟩
  have hsumT : 0 ≤ ∑ s ∈ Finset.range r₀, T s := Finset.sum_nonneg fun s _ => hT0 s
  have hC6 : 6 ≤ C₁ + ∑ s ∈ Finset.range r₀, T s := by
    simp only [C₁]
    linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hlogF : 0 ≤ Real.logb 2 r.factorial :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast Nat.factorial_pos r)
  rcases Nat.lt_or_ge r r₀ with hlt | hge
  · have hTr : T r ≤ ∑ s ∈ Finset.range r₀, T s :=
      Finset.single_le_sum (fun s _ => hT0 s) (Finset.mem_range.mpr hlt)
    have hCT : T r ≤ C₁ + ∑ s ∈ Finset.range r₀, T s := by
      simp only [C₁]
      linarith
    have hCr : C₁ + ∑ s ∈ Finset.range r₀, T s ≤ (C₁ + ∑ s ∈ Finset.range r₀, T s) * r := by
      nlinarith
    refine ⟨fun k π c' G hG hΦ => ?_, m r, c r, V r, hV r, ?_, ?_⟩
    · have h1 := one_sub_le_sum_norm (determinantUnitary_mem_unitaryGroup (hn r)) π c' hG hΦ
      have h2 := Real.logb_le_logb_of_le one_lt_two (by linarith) h1
      have h3 : Real.logb 2 r.factorial / 2 - Real.logb 2 (1 - ε) ≤ T r :=
        (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
      linarith
    · rw [← hX r, sub_self]
      simp only [frobeniusNorm, Matrix.zero_apply, norm_zero]
      norm_num
      exact hε0.le
    · have h3 : Real.logb 2 (∑ j, ‖c r j‖) ≤ T r :=
        (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
      linarith
  · have hsm := hsmall r hr hge
    have hr0 : (0 : ℝ) < r := by linarith
    refine ⟨fun k π c' G hG hΦ => ?_, ?_⟩
    · have h1 := coefficient_sum_ge hr (hn r) π c' hG hΦ
      have hκ : ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) ≤ (1 - ε) / 2 := by
        have e : ((r : ℝ) + 1) ^ 2 / (2 * (r : ℝ) ^ 10) =
            (((r : ℝ) + 1) / (r : ℝ) ^ 5) ^ 2 / 2 := by
          field_simp
        rw [e]
        have h0 : 0 ≤ ((r : ℝ) + 1) / (r : ℝ) ^ 5 := by positivity
        have hsq : (((r : ℝ) + 1) / (r : ℝ) ^ 5) ^ 2 ≤ δ := by
          calc (((r : ℝ) + 1) / (r : ℝ) ^ 5) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h0 hsm 2
            _ ≤ δ := by nlinarith
        linarith
      have hA : (1 - ε) / 2 * Real.sqrt r.factorial /
          ((r : ℝ) ^ 5 * (9 / 8 : ℝ) ^ ((r : ℝ) / 4)) ≤ ∑ j, ‖c' j‖ := by
        refine le_trans ?_ h1
        gcongr
        linarith
      have h2 := logb_sum_norm_ge_of_ge hr hε0 hε1 hA
      have h3 : C₁ * r ≤ (C₁ + ∑ s ∈ Finset.range r₀, T s) * r := by nlinarith
      linarith
    · obtain ⟨c', V', hV', hc', hW⟩ := determinantOperator_eq_sum_productOperator (hn r)
      refine ⟨_, c', V', hV', ?_, ?_⟩
      · rw [← hW]
        exact (frobeniusNorm_determinantUnitary_sub_le hr (hn r)).trans (hsm.trans hδε)
      · exact logb_sum_norm_determinantOperator hr c' (by push_cast; ring) hc' hC6

end B0208

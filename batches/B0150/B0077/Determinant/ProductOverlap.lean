module

public import B0077.Determinant.CutEntropy
public import B0077.Antisymmetric.State

@[expose] public section

namespace B0077

open Finset Matrix Equiv

section Expansion

variable {r K n : ℕ} (hn : K * (r * r) + K = n)

noncomputable def signFactor (l : Fin K) (σ : Perm (Fin r)) (q : Fin n) (a : Fin 2 × Fin 2) : ℂ :=
  Sum.elim (fun p : Fin K × Fin r × Fin r =>
    if p.1 = l then (if p.2.2 = σ p.2.1 then (rademacherValue a.2 : ℂ) else 1) else 1)
    (fun _ => 1) ((qubitEquiv hn).symm q)

theorem prod_signFactor (l : Fin K) (σ : Perm (Fin r)) (w : Fin n → Fin 2 × Fin 2) :
    ∏ q, signFactor hn l σ q (w q) = ∏ i, (rademacherValue (readControls hn w l i (σ i)) : ℂ) := by
  rw [← (qubitEquiv hn).prod_comp, Fintype.prod_sum_type]
  simp only [signFactor, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
    Finset.prod_const_one, mul_one, Fintype.prod_prod_type]
  simp [readControls]

noncomputable def operatorFunction (w : Fin n → Fin 2 × Fin 2) : ℂ :=
  (∏ i, controlIndicator hn i (w i)) *
    ∑ l, ((detAmplitude (readControls (r := r) hn w l) / Real.sqrt K : ℝ) : ℂ) *
      ∏ i, targetFactor hn l i (w i)

theorem determinantOperator_eq (y x : Fin n → Fin 2) :
    determinantOperator hn y x = operatorFunction (r := r) hn (pairConfiguration y x) := by
  have hc : readControls hn (pairConfiguration y x) = controlPart (r := r) hn x := rfl
  rw [operatorFunction, prod_controlIndicator, hc]
  simp only [prod_targetFactor]
  rw [determinantOperator_apply]
  by_cases h : controlPart hn y = controlPart hn x
  · rw [ite_eq_left h, ite_eq_left h, h, one_mul, blockOperator, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

theorem detAmplitude_readControls (l : Fin K) (w : Fin n → Fin 2 × Fin 2) :
    ((detAmplitude (readControls (r := r) hn w l) : ℝ) : ℂ) =
      ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) / (Real.sqrt r.factorial : ℂ) *
        ∏ q, signFactor hn l σ q (w q) := by
  rw [detAmplitude, Complex.ofReal_div, det_signMatrix_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [prod_signFactor]
  ring

noncomputable def overlapFactor (Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : Fin K)
    (σ : Perm (Fin r)) (q : Fin n) (a : Fin 2 × Fin 2) : ℂ :=
  star (Y q a.1 a.2) * controlIndicator hn q a * targetFactor hn l q a * signFactor hn l σ q a

theorem sum_star_productOperator_mul_determinantOperator (Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ y, ∑ x, star (productOperator Y y x) * determinantOperator hn y x =
      ∑ l : Fin K, ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) /
        ((Real.sqrt K : ℂ) * (Real.sqrt r.factorial : ℂ)) *
          ∏ q, ∑ a, overlapFactor (r := r) hn Y l σ q a := by
  have e : ∀ w : Fin n → Fin 2 × Fin 2,
      star (productOperator Y (fun q => (w q).1) (fun q => (w q).2)) *
        operatorFunction (r := r) hn w =
      ∑ l : Fin K, ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) /
        ((Real.sqrt K : ℂ) * (Real.sqrt r.factorial : ℂ)) *
          ∏ q, overlapFactor (r := r) hn Y l σ q (w q) := by
    intro w
    rw [operatorFunction, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.ofReal_div, detAmplitude_readControls, Finset.sum_div, Finset.sum_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [overlapFactor, Finset.prod_mul_distrib, productOperator, star_prod]
    ring
  simp only [determinantOperator_eq]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)).symm
    (fun p : (Fin n → Fin 2) × (Fin n → Fin 2) =>
      star (productOperator Y p.1 p.2) * operatorFunction (r := r) hn (pairConfiguration p.1 p.2))
    (fun w => star (productOperator Y (fun q => (w q).1) (fun q => (w q).2)) *
      operatorFunction (r := r) hn w) fun p => rfl).trans ?_
  refine (Finset.sum_congr rfl fun w _ => e w).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, Fintype.prod_sum]

end Expansion
section Bound

variable {r K n : ℕ} (hn : K * (r * r) + K = n)

def diagonalSum (Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := star (Y 0 0) + star (Y 1 1)

def signedDiagonalSum (Y : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := star (Y 0 0) - star (Y 1 1)

theorem sum_overlapFactor_control (Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : Fin K)
    (σ : Perm (Fin r)) (p : Fin K × Fin r × Fin r) :
    ∑ a, overlapFactor (r := r) hn Y l σ (qubitEquiv hn (Sum.inl p)) a =
      if p.1 = l then (if p.2.2 = σ p.2.1 then signedDiagonalSum (Y (qubitEquiv hn (Sum.inl p)))
        else diagonalSum (Y (qubitEquiv hn (Sum.inl p)))) else
        diagonalSum (Y (qubitEquiv hn (Sum.inl p))) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [overlapFactor, controlIndicator, targetFactor, signFactor, Equiv.symm_apply_apply,
    Sum.elim_inl]
  by_cases h1 : p.1 = l <;> by_cases h2 : p.2.2 = σ p.2.1 <;>
    simp [h1, h2, signedDiagonalSum, diagonalSum, rademacherValue, sub_eq_add_neg]

noncomputable def targetOverlap (Y : Matrix (Fin 2) (Fin 2) ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ∑ a : Fin 2 × Fin 2, star (Y a.1 a.2) * P a.1 a.2

theorem sum_overlapFactor_target (Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : Fin K)
    (σ : Perm (Fin r)) (t : Fin K) :
    ∑ a, overlapFactor (r := r) hn Y l σ (qubitEquiv hn (Sum.inr t)) a =
      targetOverlap (Y (qubitEquiv hn (Sum.inr t))) (jordanWignerFactor l t) := by
  rw [targetOverlap]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [overlapFactor, controlIndicator, targetFactor, signFactor]

theorem norm_targetOverlap_le {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ a b, ‖Y a b‖ ≤ 1)
    (l t : Fin K) : ‖targetOverlap Y (jordanWignerFactor l t)‖ ≤ 2 := by
  have h : ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      ‖targetOverlap Y P‖ ≤ ∑ a : Fin 2 × Fin 2, ‖P a.1 a.2‖ := by
    intro P
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) (hY _ _)
  refine (h _).trans ?_
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  unfold jordanWignerFactor
  split_ifs <;> norm_num [pauliX, pauliZ]

theorem norm_diagonalSum_le {Y : Matrix (Fin 2) (Fin 2) ℂ} (hY : ∀ a b, ‖Y a b‖ ≤ 1) :
    ‖diagonalSum Y‖ ≤ 2 := by
  rw [diagonalSum]
  refine (norm_add_le _ _).trans ?_
  rw [norm_star, norm_star]
  linarith [hY 0 0, hY 1 1]

theorem norm_sq_signedDiagonalSum_add_le {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : ∀ a b, ‖Y a b‖ ≤ 1) : ‖signedDiagonalSum Y‖ ^ 2 + ‖diagonalSum Y‖ ^ 2 ≤ 4 := by
  have h := parallelogram_law_with_norm ℝ (star (Y 0 0)) (star (Y 1 1))
  rw [signedDiagonalSum, diagonalSum, sq, sq]
  rw [norm_star, norm_star] at h
  have h0 := hY 0 0
  have h1 := hY 1 1
  have : ‖Y 0 0‖ * ‖Y 0 0‖ + ‖Y 1 1‖ * ‖Y 1 1‖ ≤ 2 := by
    nlinarith [norm_nonneg (Y 0 0), norm_nonneg (Y 1 1)]
  linarith

noncomputable def blockOverlapMatrix (Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : Fin K) :
    Matrix (Fin r) (Fin r) ℂ := fun i k => ∏ j,
  if j = k then signedDiagonalSum (Y (qubitEquiv hn (Sum.inl (l, i, j))))
    else diagonalSum (Y (qubitEquiv hn (Sum.inl (l, i, j))))

theorem norm_det_blockOverlapMatrix_le {Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hY : ∀ q a b, ‖Y q a b‖ ≤ 1) (l : Fin K) :
    ‖(blockOverlapMatrix (r := r) hn Y l).det‖ ≤ 2 ^ (r * r) := by
  set M := blockOverlapMatrix (r := r) hn Y l
  have hrow : ∀ i, ∑ k, ‖M i k‖ ^ 2 ≤ 4 ^ r := by
    intro i
    let x : Fin r → Fin 2 → ℝ := fun j c => if c = 1 then
      ‖signedDiagonalSum (Y (qubitEquiv hn (Sum.inl (l, i, j))))‖ ^ 2 else
      ‖diagonalSum (Y (qubitEquiv hn (Sum.inl (l, i, j))))‖ ^ 2
    have hx : ∀ k, ‖M i k‖ ^ 2 = ∏ j, x j (if k = j then 1 else 0) := by
      intro k
      simp only [M, blockOverlapMatrix, norm_prod, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases h : j = k
      · subst h
        simp [x]
      · simp [x, h, Ne.symm h]
    simp only [hx]
    refine (sum_prod_indicator_le x fun j c => by unfold x; split_ifs <;> positivity).trans ?_
    calc ∏ j, ∑ c, x j c ≤ ∏ _j : Fin r, (4 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun c _ => by
            unfold x; split_ifs <;> positivity) fun j _ => ?_
          rw [Fin.sum_univ_two]
          simp only [x, zero_ne_one, ↓reduceIte]
          linarith [norm_sq_signedDiagonalSum_add_le (hY (qubitEquiv hn (Sum.inl (l, i, j))))]
      _ = 4 ^ r := by simp
  have h := norm_det_sq_le_prod_sum_norm_sq M
  have h2 : ‖M.det‖ ^ 2 ≤ (2 ^ (r * r)) ^ 2 := by
    calc ‖M.det‖ ^ 2 ≤ ∏ i, ∑ k, ‖M i k‖ ^ 2 := h
      _ ≤ ∏ _i : Fin r, (4 : ℝ) ^ r :=
          Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
            fun i _ => hrow i
      _ = (2 ^ (r * r)) ^ 2 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul,
            show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring_nf
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

end Bound
section OverlapBound

variable {r K n : ℕ} (hn : K * (r * r) + K = n)

theorem sum_sign_mul_prod_sum_overlapFactor (Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (l : Fin K) :
    ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) * ∏ q, ∑ a, overlapFactor (r := r) hn Y l σ q a =
      (∏ t, targetOverlap (Y (qubitEquiv hn (Sum.inr t))) (jordanWignerFactor l t)) *
        (∏ l' ∈ univ.erase l, ∏ i : Fin r, ∏ j : Fin r,
          diagonalSum (Y (qubitEquiv hn (Sum.inl (l', i, j))))) *
        (blockOverlapMatrix (r := r) hn Y l).det := by
  have hq : ∀ σ : Perm (Fin r), ∏ q, ∑ a, overlapFactor (r := r) hn Y l σ q a =
      (∏ i, blockOverlapMatrix (r := r) hn Y l i (σ i)) *
        (∏ l' ∈ univ.erase l, ∏ i : Fin r, ∏ j : Fin r,
          diagonalSum (Y (qubitEquiv hn (Sum.inl (l', i, j))))) *
        ∏ t, targetOverlap (Y (qubitEquiv hn (Sum.inr t))) (jordanWignerFactor l t) := by
    intro σ
    rw [← (qubitEquiv hn).prod_comp, Fintype.prod_sum_type]
    simp only [sum_overlapFactor_control, sum_overlapFactor_target]
    congr 1
    rw [Fintype.prod_prod_type, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    congr 1
    · simp only [↓reduceIte, Fintype.prod_prod_type, blockOverlapMatrix]
    · refine Finset.prod_congr rfl fun l' hl' => ?_
      have hne : l' ≠ l := Finset.ne_of_mem_erase hl'
      simp [hne, Fintype.prod_prod_type]
  simp only [hq]
  rw [← det_transpose, det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [transpose_apply]
  ring

theorem norm_sum_star_productOperator_mul_determinantOperator_le (hK : 0 < K)
    (Y : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (hY : ∀ q a b, ‖Y q a b‖ ≤ 1) :
    ‖∑ y, ∑ x, star (productOperator Y y x) * determinantOperator (r := r) hn y x‖ ≤
      2 ^ n * Real.sqrt K / Real.sqrt r.factorial := by
  have hKr : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.mpr (by exact_mod_cast hK)
  have hfr : (0 : ℝ) < Real.sqrt r.factorial :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos r)
  have hl : ∀ l : Fin K, ‖∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) /
      ((Real.sqrt K : ℂ) * (Real.sqrt r.factorial : ℂ)) *
        ∏ q, ∑ a, overlapFactor (r := r) hn Y l σ q a‖ ≤
      2 ^ n / (Real.sqrt K * Real.sqrt r.factorial) := by
    intro l
    have e : ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) /
        ((Real.sqrt K : ℂ) * (Real.sqrt r.factorial : ℂ)) *
          ∏ q, ∑ a, overlapFactor (r := r) hn Y l σ q a =
        (∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) *
          ∏ q, ∑ a, overlapFactor (r := r) hn Y l σ q a) /
          ((Real.sqrt K : ℂ) * (Real.sqrt r.factorial : ℂ)) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e, sum_sign_mul_prod_sum_overlapFactor, norm_div, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hKr, abs_of_pos hfr]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hT : ‖∏ t, targetOverlap (Y (qubitEquiv hn (Sum.inr t))) (jordanWignerFactor l t)‖ ≤
        2 ^ K := by
      rw [norm_prod]
      calc ∏ t, ‖targetOverlap (Y (qubitEquiv hn (Sum.inr t))) (jordanWignerFactor l t)‖ ≤
          ∏ _t : Fin K, (2 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              fun t _ => norm_targetOverlap_le (hY _) l t
        _ = 2 ^ K := by simp
    have hG : ‖∏ l' ∈ univ.erase l, ∏ i : Fin r, ∏ j : Fin r,
        diagonalSum (Y (qubitEquiv hn (Sum.inl (l', i, j))))‖ ≤ (2 ^ (r * r)) ^ (K - 1) := by
      rw [norm_prod]
      calc ∏ l' ∈ univ.erase l, ‖∏ i : Fin r, ∏ j : Fin r,
            diagonalSum (Y (qubitEquiv hn (Sum.inl (l', i, j))))‖ ≤
          ∏ _l' ∈ univ.erase l, (2 : ℝ) ^ (r * r) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l' _ => ?_
            rw [norm_prod]
            calc ∏ i : Fin r, ‖∏ j : Fin r, diagonalSum (Y (qubitEquiv hn (Sum.inl (l', i, j))))‖
                ≤ ∏ _i : Fin r, ∏ _j : Fin r, (2 : ℝ) := by
                  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
                  rw [norm_prod]
                  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                    fun j _ => norm_diagonalSum_le (hY _)
              _ = 2 ^ (r * r) := by simp [← pow_mul]
        _ = (2 ^ (r * r)) ^ (K - 1) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
              Finset.card_univ, Fintype.card_fin]
    have hD := norm_det_blockOverlapMatrix_le (r := r) hn hY l
    calc ‖∏ t, targetOverlap (Y (qubitEquiv hn (Sum.inr t))) (jordanWignerFactor l t)‖ *
          ‖∏ l' ∈ univ.erase l, ∏ i : Fin r, ∏ j : Fin r,
            diagonalSum (Y (qubitEquiv hn (Sum.inl (l', i, j))))‖ *
          ‖(blockOverlapMatrix (r := r) hn Y l).det‖ ≤
        2 ^ K * (2 ^ (r * r)) ^ (K - 1) * 2 ^ (r * r) := by
          gcongr
      _ = 2 ^ n := by
          rw [← hn, ← pow_mul, ← pow_add, ← pow_add]
          congr 1
          obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          ring
  rw [sum_star_productOperator_mul_determinantOperator]
  calc ‖∑ l : Fin K, ∑ σ : Perm (Fin r), ((Perm.sign σ : ℤ) : ℂ) /
        ((Real.sqrt K : ℂ) * (Real.sqrt r.factorial : ℂ)) *
          ∏ q, ∑ a, overlapFactor (r := r) hn Y l σ q a‖ ≤
      ∑ _l : Fin K, 2 ^ n / (Real.sqrt K * Real.sqrt r.factorial) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hl l)
    _ = 2 ^ n * Real.sqrt K / Real.sqrt r.factorial := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hK' : (K : ℝ) = Real.sqrt K * Real.sqrt K :=
          (Real.mul_self_sqrt (Nat.cast_nonneg K)).symm
        nth_rewrite 1 [hK']
        field_simp

end OverlapBound

end B0077

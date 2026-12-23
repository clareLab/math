module

public import B0077.Determinant.SignMatrix
public import B0077.Determinant.OperatorRank
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace B0077

open Finset Matrix

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

section ProductOperator

variable {K q : ℕ}

theorem productOperator_mul (V V' : Fin K → Matrix (Fin q) (Fin q) ℂ) :
    productOperator V * productOperator V' = productOperator (fun t => V t * V' t) := by
  ext y x
  simp only [productOperator, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.prod_mul_distrib]

theorem productOperator_one :
    productOperator (fun _ : Fin K => (1 : Matrix (Fin q) (Fin q) ℂ)) = 1 := by
  ext y x
  simp only [productOperator, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ : ∃ t, y t ≠ x t := not_forall.mp fun hc => h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [ite_eq_right ht])

theorem isHermitian_productOperator {V : Fin K → Matrix (Fin q) (Fin q) ℂ}
    (hV : ∀ t, (V t).IsHermitian) : (productOperator V).IsHermitian := by
  ext y x
  simp only [conjTranspose_apply, productOperator, star_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← conjTranspose_apply, (hV t).eq]

theorem productOperator_eq_neg {V V' : Fin K → Matrix (Fin 2) (Fin 2) ℂ} (t₀ : Fin K)
    (h₀ : V t₀ = -V' t₀) (h : ∀ t, t ≠ t₀ → V t = V' t) :
    productOperator V = -productOperator V' := by
  ext y x
  simp only [productOperator, Matrix.neg_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀), h₀, Matrix.neg_apply, neg_mul]
  congr 2
  exact Finset.prod_congr rfl fun t ht => by rw [h t (Finset.ne_of_mem_erase ht)]

def jordanWignerFactor (l t : Fin K) : Matrix (Fin 2) (Fin 2) ℂ :=
  if t < l then pauliZ else if t = l then pauliX else 1

def jordanWignerOperator (l : Fin K) : Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℂ :=
  productOperator (jordanWignerFactor l)

theorem isHermitian_jordanWignerOperator (l : Fin K) : (jordanWignerOperator l).IsHermitian := by
  refine isHermitian_productOperator fun t => ?_
  unfold jordanWignerFactor
  split_ifs
  · exact isHermitian_pauliZ
  · exact isHermitian_pauliX
  · exact isHermitian_one

theorem jordanWignerOperator_mul_self (l : Fin K) :
    jordanWignerOperator l * jordanWignerOperator l = 1 := by
  rw [jordanWignerOperator, productOperator_mul, ← productOperator_one]
  congr 1
  funext t
  unfold jordanWignerFactor
  split_ifs
  · exact pauliZ_mul_self
  · exact pauliX_mul_self
  · exact Matrix.one_mul 1

theorem jordanWignerOperator_anticomm_of_lt {l m : Fin K} (hlm : l < m) :
    jordanWignerOperator l * jordanWignerOperator m =
      -(jordanWignerOperator m * jordanWignerOperator l) := by
  rw [jordanWignerOperator, jordanWignerOperator, productOperator_mul, productOperator_mul]
  refine productOperator_eq_neg l ?_ fun t ht => ?_
  · simp only [jordanWignerFactor, lt_irrefl, hlm, ↓reduceIte]
    exact pauliX_mul_pauliZ
  · simp only [jordanWignerFactor]
    rcases lt_or_gt_of_ne ht with h | h
    · have h' : t < m := h.trans hlm
      simp [h, h']
    · have h1 : ¬ t < l := not_lt.mpr h.le
      have h2 : t ≠ l := ht
      simp [h1, h2]

theorem jordanWignerOperator_anticomm (l m : Fin K) :
    jordanWignerOperator l * jordanWignerOperator m +
      jordanWignerOperator m * jordanWignerOperator l = if l = m then (2 : ℂ) • 1 else 0 := by
  rcases lt_trichotomy l m with h | h | h
  · rw [jordanWignerOperator_anticomm_of_lt h, ite_eq_right h.ne, neg_add_cancel]
  · subst h
    rw [ite_eq_left rfl, jordanWignerOperator_mul_self, two_smul]
  · rw [jordanWignerOperator_anticomm_of_lt h, ite_eq_right h.ne', add_neg_cancel]

theorem sum_smul_mul_sum_smul {M : Type*} [Fintype M] [DecidableEq M]
    (C : Fin K → Matrix M M ℂ)
    (hC : ∀ l m, C l * C m + C m * C l = if l = m then (2 : ℂ) • 1 else 0) (a : Fin K → ℂ) :
    (∑ l, a l • C l) * (∑ l, a l • C l) = (∑ l, a l ^ 2) • 1 := by
  have hS : (∑ l, a l • C l) * (∑ l, a l • C l) = ∑ l, ∑ m, (a l * a m) • (C l * C m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm]
  have hS' : (∑ l, a l • C l) * (∑ l, a l • C l) = ∑ l, ∑ m, (a l * a m) • (C m * C l) := by
    rw [hS, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm (a m)]
  have h2 : (2 : ℂ) • ((∑ l, a l • C l) * (∑ l, a l • C l)) =
      (2 : ℂ) • ((∑ l, a l ^ 2) • (1 : Matrix M M ℂ)) := by
    rw [two_smul]
    nth_rewrite 1 [hS]
    rw [hS', ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← smul_add, hC, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  exact smul_right_injective _ two_ne_zero h2

end ProductOperator

section Construction

variable {r K n : ℕ}

noncomputable def qubitEquiv (hn : K * (r * r) + K = n) :
    (Fin K × Fin r × Fin r) ⊕ Fin K ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod, hn])

noncomputable def controlPart (hn : K * (r * r) + K = n) (x : Fin n → Fin 2) :
    Fin K → Fin r → Fin r → Fin 2 :=
  fun l i j => x (qubitEquiv hn (Sum.inl (l, i, j)))

noncomputable def targetPart (hn : K * (r * r) + K = n) (x : Fin n → Fin 2) : Fin K → Fin 2 :=
  fun t => x (qubitEquiv hn (Sum.inr t))

noncomputable def configurationEquiv (hn : K * (r * r) + K = n) :
    (Fin n → Fin 2) ≃ (Fin K → Fin 2) × (Fin K → Fin r → Fin r → Fin 2) where
  toFun x := (targetPart hn x, controlPart hn x)
  invFun p := fun i => Sum.elim (fun q : Fin K × Fin r × Fin r => p.2 q.1 q.2.1 q.2.2) p.1
    ((qubitEquiv hn).symm i)
  left_inv x := by
    funext i
    obtain ⟨q, rfl⟩ := (qubitEquiv hn).surjective i
    rcases q with ⟨l, i, j⟩ | t <;> simp [controlPart, targetPart]
  right_inv p := by
    rcases p with ⟨t, c⟩
    refine Prod.ext ?_ ?_
    · funext u
      simp [targetPart]
    · funext l i j
      simp [controlPart]

theorem configurationEquiv_apply (hn : K * (r * r) + K = n) (x : Fin n → Fin 2) :
    configurationEquiv hn x = (targetPart hn x, controlPart hn x) := rfl

noncomputable def detAmplitude (X : Fin r → Fin r → Fin 2) : ℝ :=
  (signMatrix X).det / Real.sqrt r.factorial

noncomputable def meanSquare (c : Fin K → Fin r → Fin r → Fin 2) : ℝ :=
  (∑ l, detAmplitude (c l) ^ 2) / K

theorem meanSquare_nonneg (c : Fin K → Fin r → Fin r → Fin 2) : 0 ≤ meanSquare c :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg K)

noncomputable def blockOperator (c : Fin K → Fin r → Fin r → Fin 2) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℂ :=
  ∑ l, ((detAmplitude (c l) / Real.sqrt K : ℝ) : ℂ) • jordanWignerOperator l

theorem isHermitian_blockOperator (c : Fin K → Fin r → Fin r → Fin 2) :
    (blockOperator c).IsHermitian := by
  unfold IsHermitian
  rw [blockOperator, conjTranspose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [conjTranspose_smul, (isHermitian_jordanWignerOperator l).eq, Complex.star_def,
    Complex.conj_ofReal]

theorem blockOperator_mul_self (c : Fin K → Fin r → Fin r → Fin 2) :
    blockOperator c * blockOperator c = ((meanSquare c : ℝ) : ℂ) • 1 := by
  rw [blockOperator, sum_smul_mul_sum_smul _ jordanWignerOperator_anticomm]
  congr 1
  have h : ∀ l, (detAmplitude (c l) / Real.sqrt K) ^ 2 = detAmplitude (c l) ^ 2 / K := fun l => by
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  rw [meanSquare, Finset.sum_div, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← h, Complex.ofReal_pow]

noncomputable def blockUnitary (c : Fin K → Fin r → Fin r → Fin 2) :
    Matrix (Fin K → Fin 2) (Fin K → Fin 2) ℂ :=
  if meanSquare c = 0 then 1 else ((1 / Real.sqrt (meanSquare c) : ℝ) : ℂ) • blockOperator c

theorem conjTranspose_blockUnitary_mul (c : Fin K → Fin r → Fin r → Fin 2) :
    (blockUnitary c)ᴴ * blockUnitary c = 1 := by
  unfold blockUnitary
  split_ifs with h
  · rw [conjTranspose_one, Matrix.one_mul]
  · rw [conjTranspose_smul, (isHermitian_blockOperator c).eq, smul_mul_smul_comm,
      blockOperator_mul_self, smul_smul, Complex.star_def, Complex.conj_ofReal]
    · have hs := meanSquare_nonneg c
      have hpos : 0 < meanSquare c := lt_of_le_of_ne hs (Ne.symm h)
      have : ((1 / Real.sqrt (meanSquare c) : ℝ) : ℂ) * ((1 / Real.sqrt (meanSquare c) : ℝ) : ℂ) *
          ((meanSquare c : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hs, one_div_mul_cancel hpos.ne']
      rw [this, one_smul]

noncomputable def determinantUnitary (hn : K * (r * r) + K = n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  (blockDiagonal fun c => blockUnitary c).submatrix (configurationEquiv hn) (configurationEquiv hn)

noncomputable def determinantOperator (hn : K * (r * r) + K = n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  (blockDiagonal fun c => blockOperator c).submatrix (configurationEquiv hn) (configurationEquiv hn)

noncomputable def determinantApproximant (hn : K * (r * r) + K = n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  (blockDiagonal fun c => (((3 - meanSquare c) / 2 : ℝ) : ℂ) • blockOperator c).submatrix
    (configurationEquiv hn) (configurationEquiv hn)

theorem determinantUnitary_mem_unitaryGroup (hn : K * (r * r) + K = n) :
    determinantUnitary hn ∈ unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, determinantUnitary, conjTranspose_submatrix,
    submatrix_mul_equiv, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
  have h : (fun c => (blockUnitary (r := r) (K := K) c)ᴴ * blockUnitary c) = 1 :=
    funext fun c => conjTranspose_blockUnitary_mul c
  rw [h, blockDiagonal_one, submatrix_one_equiv]

theorem determinantOperator_apply (hn : K * (r * r) + K = n) (y x : Fin n → Fin 2) :
    determinantOperator hn y x = if controlPart hn y = controlPart hn x then
      blockOperator (controlPart hn y) (targetPart hn y) (targetPart hn x) else 0 := by
  simp [determinantOperator, configurationEquiv_apply, blockDiagonal_apply]

end Construction

end B0077

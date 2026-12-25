module

public import B0110.KroneckerProduct

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements
open scoped ComplexOrder

noncomputable section

section Cube

variable {T : Type} [Fintype T] [DecidableEq T]

theorem matrixFunction_add_smul_of_cube (f : ℝ → ℂ) {M : Matrix T T ℂ} (hM : M.IsHermitian)
    (hM3 : M * M * M = M) (a b : ℝ) (hb : b ≠ 0) :
    matrixFunction f ((a : ℂ) • 1 + (b : ℂ) • M) =
      f a • (1 - M * M) + (f (a + b) / 2) • (M * M + M) + (f (a - b) / 2) • (M * M - M) := by
  have hA : ((a : ℂ) • 1 + (b : ℂ) • M).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, hM.eq,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  have he := isOrthonormalEigenbasis_eigenvectorBasis hA
  rw [matrixFunction_eq_of_eigenbasis f hA he]
  refine (eq_sum_of_mulVec_eq he.compl fun j => ?_).symm
  set e : T → ℂ := ⇑(hA.eigenvectorBasis j) with he_def
  set l : ℝ := hA.eigenvalues j with hl_def
  have heig : ((a : ℂ) • 1 + (b : ℂ) • M) *ᵥ e = (l : ℂ) • e := he.eigen j
  have he0 : e ≠ 0 := by
    intro h
    have h1 : star e ⬝ᵥ e = if j = j then 1 else 0 := he.orth j j
    rw [h] at h1
    simp at h1
  have h1 : (a : ℂ) • e + (b : ℂ) • (M *ᵥ e) = (l : ℂ) • e := by
    rw [← heig, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  set μ : ℝ := (l - a) / b with hμ_def
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hMe : M *ᵥ e = (μ : ℂ) • e := by
    funext k
    have h2 := congrFun h1 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    simp only [Pi.smul_apply, smul_eq_mul, hμ_def, Complex.ofReal_div, Complex.ofReal_sub]
    rw [div_mul_eq_mul_div, eq_div_iff hb']
    linear_combination h2
  have hMMe : (M * M) *ᵥ e = ((μ * μ : ℝ) : ℂ) • e := by
    rw [← mulVec_mulVec, hMe, mulVec_smul, hMe, smul_smul]
    push_cast
    rfl
  have hμ3 : μ * μ * μ = μ := by
    have h3 : (M * M * M) *ᵥ e = M *ᵥ e := by rw [hM3]
    rw [← mulVec_mulVec, hMe, mulVec_smul, hMMe, smul_smul] at h3
    have h4 := smul_left_injective ℂ he0 h3
    rw [mul_assoc]
    exact_mod_cast h4
  have hl : l = a + μ * b := by
    rw [hμ_def, div_mul_cancel₀ _ hb]
    ring
  have hR : (f a • (1 - M * M) + (f (a + b) / 2) • (M * M + M) +
      (f (a - b) / 2) • (M * M - M)) *ᵥ e =
      (f a * (1 - μ * μ) + f (a + b) / 2 * (μ * μ + μ) + f (a - b) / 2 * (μ * μ - μ)) • e := by
    simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hMMe, hMe]
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hR]
  congr 1
  have hcases : μ = 0 ∨ μ = 1 ∨ μ = -1 := by
    have h5 : μ * ((μ - 1) * (μ + 1)) = 0 := by linear_combination hμ3
    rcases mul_eq_zero.1 h5 with h | h
    · exact Or.inl h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  rcases hcases with h | h | h
  · rw [hl, h, zero_mul, add_zero]
    push_cast
    ring
  · rw [hl, h, one_mul]
    push_cast
    ring
  · rw [hl, h, neg_one_mul, ← sub_eq_add_neg]
    push_cast
    ring

end Cube

section Qubit

def qubitIsometry (n : ℕ) (h : 2 ≤ n) : Matrix (Fin n) (Fin 2) ℂ :=
  fun k a => if k = Fin.castLE h a then 1 else 0

def embedQubit (n : ℕ) (h : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  qubitIsometry n h * M * (qubitIsometry n h)ᴴ

theorem conjTranspose_qubitIsometry_mul (n : ℕ) (h : 2 ≤ n) :
    (qubitIsometry n h)ᴴ * qubitIsometry n h = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h a)]
  · simp [qubitIsometry, Matrix.one_apply, (Fin.castLE_injective h).eq_iff]
  · intro k _ hk
    simp [qubitIsometry, hk]
  · simp

theorem embedQubit_mul (n : ℕ) (h : 2 ≤ n) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    embedQubit n h M * embedQubit n h N = embedQubit n h (M * N) := by
  unfold embedQubit
  have h1 : qubitIsometry n h * M * (qubitIsometry n h)ᴴ * (qubitIsometry n h * N *
      (qubitIsometry n h)ᴴ) = qubitIsometry n h * M * ((qubitIsometry n h)ᴴ *
      qubitIsometry n h) * N * (qubitIsometry n h)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, conjTranspose_qubitIsometry_mul, Matrix.mul_one, Matrix.mul_assoc _ M N]

theorem trace_embedQubit (n : ℕ) (h : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedQubit n h M).trace = M.trace := by
  unfold embedQubit
  rw [trace_mul_comm, ← Matrix.mul_assoc, conjTranspose_qubitIsometry_mul, Matrix.one_mul]

theorem conjTranspose_embedQubit (n : ℕ) (h : 2 ≤ n) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (embedQubit n h M)ᴴ = embedQubit n h Mᴴ := by
  simp only [embedQubit, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_pauliX : pauliX.trace = 0 := by
  simp [pauliX, Matrix.trace, Fin.sum_univ_two]

theorem trace_pauliY : pauliY.trace = 0 := by
  simp [pauliY, Matrix.trace, Fin.sum_univ_two]

theorem trace_pauliZ : pauliZ.trace = 0 := by
  simp [pauliZ, Matrix.trace, Fin.sum_univ_two]

theorem trace_pauliY_mul_pauliX_mul_pauliZ :
    (pauliY * (pauliX * pauliZ)).trace = -2 * Complex.I := by
  simp [pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  ring

theorem trace_pauliY_mul_pauliZ_mul_pauliX :
    (pauliY * (pauliZ * pauliX)).trace = 2 * Complex.I := by
  simp [pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  ring

theorem isHermitian_pauliX : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem isHermitian_pauliY : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY]

theorem isHermitian_pauliZ : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

def siteMatrix (n : ℕ) (h : 2 ≤ n) :
    Option (Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin n) (Fin n) ℂ
  | none => 1
  | some M => embedQubit n h M

def siteMul : Option (Matrix (Fin 2) (Fin 2) ℂ) → Option (Matrix (Fin 2) (Fin 2) ℂ) →
    Option (Matrix (Fin 2) (Fin 2) ℂ)
  | none, b => b
  | some M, none => some M
  | some M, some N => some (M * N)

def siteTrace (n : ℕ) : Option (Matrix (Fin 2) (Fin 2) ℂ) → ℂ
  | none => n
  | some M => M.trace

theorem siteMatrix_mul (n : ℕ) (h : 2 ≤ n) (a b : Option (Matrix (Fin 2) (Fin 2) ℂ)) :
    siteMatrix n h a * siteMatrix n h b = siteMatrix n h (siteMul a b) := by
  cases a <;> cases b <;> simp [siteMatrix, siteMul, embedQubit_mul]

theorem trace_siteMatrix (n : ℕ) (h : 2 ≤ n) (a : Option (Matrix (Fin 2) (Fin 2) ℂ)) :
    (siteMatrix n h a).trace = siteTrace n a := by
  cases a <;> simp [siteMatrix, siteTrace, trace_embedQubit]

theorem isHermitian_siteMatrix (n : ℕ) (h : 2 ≤ n) {a : Option (Matrix (Fin 2) (Fin 2) ℂ)}
    (ha : ∀ M, a = some M → M.IsHermitian) : (siteMatrix n h a).IsHermitian := by
  cases a with
  | none => exact isHermitian_one
  | some M =>
    unfold IsHermitian
    rw [siteMatrix, conjTranspose_embedQubit, (ha M rfl).eq]

end Qubit

section LocalFamily

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

def localFamily (hd : ∀ i, 2 ≤ d i) (α β γ : κ) (a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)) :
    (i : κ) → Matrix (Fin (d i)) (Fin (d i)) ℂ :=
  fun i => siteMatrix (d i) (hd i)
    (if i = α then a else if i = β then b else if i = γ then c else none)

omit [Fintype κ] in
theorem localFamily_mul (hd : ∀ i, 2 ≤ d i) (α β γ : κ)
    (a b c a' b' c' : Option (Matrix (Fin 2) (Fin 2) ℂ)) (i : κ) :
    localFamily hd α β γ a b c i * localFamily hd α β γ a' b' c' i =
      localFamily hd α β γ (siteMul a a') (siteMul b b') (siteMul c c') i := by
  simp only [localFamily, siteMatrix_mul]
  split_ifs <;> rfl

theorem kroneckerProduct_localFamily_mul (hd : ∀ i, 2 ≤ d i) (α β γ : κ)
    (a b c a' b' c' : Option (Matrix (Fin 2) (Fin 2) ℂ)) :
    kroneckerProduct (localFamily hd α β γ a b c) *
        kroneckerProduct (localFamily hd α β γ a' b' c') =
      kroneckerProduct (localFamily hd α β γ (siteMul a a') (siteMul b b') (siteMul c c')) := by
  rw [kroneckerProduct_mul]
  exact congrArg kroneckerProduct (funext (localFamily_mul hd α β γ a b c a' b' c'))

omit [Fintype κ] in
theorem localFamily_eq_one (hd : ∀ i, 2 ≤ d i) {α β γ : κ}
    {a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)} {i : κ} (hα : i ≠ α) (hβ : i = β → b = none)
    (hγ : i = γ → c = none) : localFamily hd α β γ a b c i = 1 := by
  have h : (if i = α then a else if i = β then b else if i = γ then c else none) = none := by
    by_cases h1 : i = β
    · rw [ite_eq_right hα, ite_eq_left h1, hβ h1]
    · by_cases h2 : i = γ
      · rw [ite_eq_right hα, ite_eq_right h1, ite_eq_left h2, hγ h2]
      · rw [ite_eq_right hα, ite_eq_right h1, ite_eq_right h2]
  simp only [localFamily, h, siteMatrix]

theorem isHermitian_kroneckerProduct_localFamily (hd : ∀ i, 2 ≤ d i) (α β γ : κ)
    {a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)} (ha : ∀ M, a = some M → M.IsHermitian)
    (hb : ∀ M, b = some M → M.IsHermitian) (hc : ∀ M, c = some M → M.IsHermitian) :
    (kroneckerProduct (localFamily hd α β γ a b c)).IsHermitian := by
  refine isHermitian_kroneckerProduct fun i => isHermitian_siteMatrix _ _ fun M hM => ?_
  split_ifs at hM
  · exact ha M hM
  · exact hb M hM
  · exact hc M hM

theorem trace_kroneckerProduct_localFamily (hd : ∀ i, 2 ≤ d i) {α β γ : κ} (hαβ : α ≠ β)
    (hαγ : α ≠ γ) (hβγ : β ≠ γ) (a b c : Option (Matrix (Fin 2) (Fin 2) ℂ)) :
    (kroneckerProduct (localFamily hd α β γ a b c)).trace =
      siteTrace (d α) a * siteTrace (d β) b * siteTrace (d γ) c *
        ∏ i ∈ ((Finset.univ.erase α).erase β).erase γ, (d i : ℂ) := by
  rw [trace_kroneckerProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ α),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hαβ.symm, Finset.mem_univ β⟩),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hβγ.symm, Finset.mem_erase.2
      ⟨hαγ.symm, Finset.mem_univ γ⟩⟩)]
  have hrest : ∀ i ∈ ((Finset.univ.erase α).erase β).erase γ,
      (localFamily hd α β γ a b c i).trace = (d i : ℂ) := by
    intro i hi
    simp only [Finset.mem_erase] at hi
    rw [localFamily_eq_one hd hi.2.2.1 (fun h => absurd h hi.2.1) fun h => absurd h hi.1,
      trace_one,
      Fintype.card_fin]
  rw [Finset.prod_congr rfl hrest]
  simp only [localFamily, trace_siteMatrix, ite_true, hαβ.symm, hαγ.symm, hβγ.symm, ite_false]
  ring

end LocalFamily

end

end B0110

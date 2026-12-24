module

public import B0100.SL2.Encoding
public import B0100.SL2.Decide
public import B0100.Statements.Main
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

namespace B0100

open Matrix

def sl2x : SpecialLinearGroup (Fin 2) (ZMod 29) :=
  ⟨!![0, 1; -1, 0], by rw [det_fin_two_of]; decide⟩

def sl2y : SpecialLinearGroup (Fin 2) (ZMod 29) :=
  ⟨!![1, 5; 11, -2], by rw [det_fin_two_of]; decide⟩

def sl2x' : SpecialLinearGroup (Fin 2) (ZMod 29) :=
  ⟨!![0, 2; 14, 0], by rw [det_fin_two_of]; decide⟩

def sl2y' : SpecialLinearGroup (Fin 2) (ZMod 29) :=
  ⟨!![1, 10; 20, -2], by rw [det_fin_two_of]; decide⟩

def binaryIcosahedral₁ : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 29)) :=
  Subgroup.closure {sl2x, sl2y}

def binaryIcosahedral₂ : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 29)) :=
  Subgroup.closure {sl2x', sl2y'}

theorem encode_sl2x : encode sl2x = xCode := by decide +kernel

theorem encode_sl2y : encode sl2y = yCode := by decide +kernel

theorem elementCode_valid {i : ℕ} (hi : i < 120) : codeValid (elementCode i) = true :=
  (allBelow_eq_true _ _).mp elementsValid_eq i hi

theorem elementIndex_elementCode {i : ℕ} (hi : i < 120) : elementIndex (elementCode i) = i :=
  Nat.eq_of_beq_eq_true ((allBelow_eq_true _ _).mp indexCorrect_eq i hi)

theorem memH1_elementCode {i : ℕ} (hi : i < 120) : memH1 (elementCode i) = true := by
  simp [memH1, elementIndex_elementCode hi, hi]

theorem exists_of_memH1 {c : ℕ} (h : memH1 c = true) : ∃ i < 120, elementCode i = c := by
  simp only [memH1, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  exact ⟨_, h.1, h.2⟩

theorem elementCode_zero : elementCode 0 = identityCode := by
  have h := treeCorrect_eq
  simp only [treeCorrect, Bool.and_eq_true, Nat.beq_eq] at h
  exact h.1

theorem codeIn_xCode : CodeIn binaryIcosahedral₁ xCode :=
  ⟨sl2x, Subgroup.subset_closure (by simp), encode_sl2x⟩

theorem codeIn_yCode : CodeIn binaryIcosahedral₁ yCode :=
  ⟨sl2y, Subgroup.subset_closure (by simp), encode_sl2y⟩

theorem codeIn_treeLetter (i : ℕ) : CodeIn binaryIcosahedral₁ (treeLetter i) := by
  unfold treeLetter
  cases Nat.beq (entry treeLetters 1 i) 0
  · exact codeIn_yCode
  · exact codeIn_xCode

theorem codeIn_elementCode {i : ℕ} (hi : i < 120) : CodeIn binaryIcosahedral₁ (elementCode i) := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  have h := treeCorrect_eq
  simp only [treeCorrect, Bool.and_eq_true] at h
  have hi' := (allBelow_eq_true _ _).mp h.2 i hi
  simp only [Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at hi'
  rcases hi' with rfl | ⟨hp, he⟩
  · rw [elementCode_zero]
    exact codeIn_identity
  · rw [← he]
    exact (ih _ hp (by omega)).mul (codeIn_treeLetter i)

theorem mem_binaryIcosahedral₁_of_memH1 {g : SpecialLinearGroup (Fin 2) (ZMod 29)}
    (h : memH1 (encode g) = true) : g ∈ binaryIcosahedral₁ := by
  obtain ⟨i, hi, he⟩ := exists_of_memH1 h
  rw [← codeIn_encode_iff, ← he]
  exact codeIn_elementCode hi

theorem memH1_mulCode {c c' : ℕ} (h : memH1 c = true)
    (hc' : c' = xCode ∨ c' = yCode ∨ c' = invCode xCode ∨ c' = invCode yCode) :
    memH1 (mulCode c c') = true := by
  obtain ⟨i, hi, rfl⟩ := exists_of_memH1 h
  have := (allBelow_eq_true _ _).mp generatorClosed_eq i hi
  simp only [Bool.and_eq_true] at this
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
  rcases hc' with rfl | rfl | rfl | rfl
  · exact h1
  · exact h3
  · exact h2
  · exact h4

theorem memH1_of_mem {g : SpecialLinearGroup (Fin 2) (ZMod 29)} (h : g ∈ binaryIcosahedral₁) :
    memH1 (encode g) = true := by
  induction h using Subgroup.closure_induction_right with
  | one =>
    rw [encode_one, ← elementCode_zero]
    exact memH1_elementCode (by norm_num)
  | mul_right x _ y hy ih =>
    rw [encode_mul]
    rcases hy with rfl | rfl
    · exact memH1_mulCode ih (by rw [encode_sl2x]; simp)
    · exact memH1_mulCode ih (by rw [encode_sl2y]; simp)
  | mul_inv_cancel x _ y hy ih =>
    rw [encode_mul, encode_inv]
    rcases hy with rfl | rfl
    · exact memH1_mulCode ih (by rw [encode_sl2x]; simp)
    · exact memH1_mulCode ih (by rw [encode_sl2y]; simp)

theorem mem_binaryIcosahedral₁_iff (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    g ∈ binaryIcosahedral₁ ↔ memH1 (encode g) = true :=
  ⟨memH1_of_mem, mem_binaryIcosahedral₁_of_memH1⟩

noncomputable def elementOf (i : ℕ) : SpecialLinearGroup (Fin 2) (ZMod 29) :=
  ofCode (elementCode i)

theorem encode_elementOf {i : ℕ} (hi : i < 120) : encode (elementOf i) = elementCode i :=
  encode_ofCode (elementCode_valid hi)

theorem elementOf_mem {i : ℕ} (hi : i < 120) : elementOf i ∈ binaryIcosahedral₁ := by
  rw [← codeIn_encode_iff, encode_elementOf hi]
  exact codeIn_elementCode hi

theorem ofCode_encode (g : SpecialLinearGroup (Fin 2) (ZMod 29)) : ofCode (encode g) = g :=
  encode_injective (encode_ofCode (codeValid_encode g))

theorem exists_elementOf {g : SpecialLinearGroup (Fin 2) (ZMod 29)}
    (h : g ∈ binaryIcosahedral₁) : ∃ i < 120, elementOf i = g := by
  obtain ⟨i, hi, he⟩ := exists_of_memH1 (memH1_of_mem h)
  exact ⟨i, hi, by rw [elementOf, he, ofCode_encode]⟩

theorem card_binaryIcosahedral₁ : Nat.card binaryIcosahedral₁ = 120 := by
  let f : Fin 120 → binaryIcosahedral₁ := fun i => ⟨elementOf i, elementOf_mem i.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      have := congrArg (fun g : binaryIcosahedral₁ => elementIndex (encode g.1)) hij
      simp only [f, encode_elementOf i.2, encode_elementOf j.2, elementIndex_elementCode i.2,
        elementIndex_elementCode j.2] at this
      exact Fin.ext this
    · rintro ⟨g, hg⟩
      obtain ⟨i, hi, rfl⟩ := exists_elementOf hg
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem thirty_eq_one : (30 : ZMod 29) = 1 := by decide

def diagAutMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 29)) : Matrix (Fin 2) (Fin 2) (ZMod 29) :=
  !![A 0 0, 2 * A 0 1; 15 * A 1 0, A 1 1]

def diagAutInvMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 29)) : Matrix (Fin 2) (Fin 2) (ZMod 29) :=
  !![A 0 0, 15 * A 0 1; 2 * A 1 0, A 1 1]

theorem det_diagAutMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 29)) :
    (diagAutMatrix A).det = A.det := by
  rw [diagAutMatrix, det_fin_two_of, det_fin_two]
  linear_combination (A 0 1 * A 1 0) * (-thirty_eq_one)

theorem det_diagAutInvMatrix (A : Matrix (Fin 2) (Fin 2) (ZMod 29)) :
    (diagAutInvMatrix A).det = A.det := by
  rw [diagAutInvMatrix, det_fin_two_of, det_fin_two]
  linear_combination (A 0 1 * A 1 0) * (-thirty_eq_one)

theorem diagAutMatrix_mul (A B : Matrix (Fin 2) (Fin 2) (ZMod 29)) :
    diagAutMatrix (A * B) = diagAutMatrix A * diagAutMatrix B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagAutMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [thirty_eq_one]

theorem fifteen_mul_two_mul (x : ZMod 29) : 15 * (2 * x) = x := by
  linear_combination x * thirty_eq_one

theorem two_mul_fifteen_mul (x : ZMod 29) : 2 * (15 * x) = x := by
  linear_combination x * thirty_eq_one

noncomputable def diagAut : SpecialLinearGroup (Fin 2) (ZMod 29) ≃*
    SpecialLinearGroup (Fin 2) (ZMod 29) where
  toFun g := SpecialLinearGroup.mk (diagAutMatrix g.1)
    (by rw [det_diagAutMatrix, SpecialLinearGroup.det_coe])
  invFun g := SpecialLinearGroup.mk (diagAutInvMatrix g.1)
    (by rw [det_diagAutInvMatrix, SpecialLinearGroup.det_coe])
  left_inv g := by
    ext i j
    show diagAutInvMatrix (diagAutMatrix g.1) i j = g.1 i j
    fin_cases i <;> fin_cases j <;>
      simp [diagAutMatrix, diagAutInvMatrix, fifteen_mul_two_mul, two_mul_fifteen_mul]
  right_inv g := by
    ext i j
    show diagAutMatrix (diagAutInvMatrix g.1) i j = g.1 i j
    fin_cases i <;> fin_cases j <;>
      simp [diagAutMatrix, diagAutInvMatrix, fifteen_mul_two_mul, two_mul_fifteen_mul]
  map_mul' g h := by
    ext i j
    show diagAutMatrix (g.1 * h.1) i j = (diagAutMatrix g.1 * diagAutMatrix h.1) i j
    rw [diagAutMatrix_mul]

theorem two_val : (2 : ZMod 29).val = 2 := rfl

theorem fifteen_val : (15 : ZMod 29).val = 15 := rfl

theorem encode_diagAut (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    encode (diagAut g) = diagAutCode (encode g) := by
  obtain ⟨a1, b1, c1, d1, -⟩ := encode_digits g
  simp only [diagAutCode, a1, b1, c1, d1]
  simp only [encode, diagAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, SpecialLinearGroup.coe_mk,
    diagAutMatrix, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, ZMod.val_mul, two_val,
    fifteen_val]

theorem encode_diagAut_symm (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    encode (diagAut.symm g) = diagAutInvCode (encode g) := by
  obtain ⟨a1, b1, c1, d1, -⟩ := encode_digits g
  simp only [diagAutInvCode, a1, b1, c1, d1]
  simp only [encode, diagAut, MulEquiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_symm_mk,
    SpecialLinearGroup.coe_mk,
    diagAutInvMatrix, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one,
    ZMod.val_mul, two_val, fifteen_val]

theorem diagAut_sl2x : diagAut sl2x = sl2x' := by
  apply encode_injective
  rw [encode_diagAut, encode_sl2x]
  decide +kernel

theorem diagAut_sl2y : diagAut sl2y = sl2y' := by
  apply encode_injective
  rw [encode_diagAut, encode_sl2y]
  decide +kernel

theorem binaryIcosahedral₂_eq :
    binaryIcosahedral₂ = binaryIcosahedral₁.map diagAut.toMonoidHom := by
  rw [binaryIcosahedral₁, MonoidHom.map_closure, Set.image_pair]
  simp only [MulEquiv.coe_toMonoidHom, diagAut_sl2x, diagAut_sl2y]
  rfl

theorem mem_binaryIcosahedral₂_iff (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    g ∈ binaryIcosahedral₂ ↔ memH2 (encode g) = true := by
  rw [binaryIcosahedral₂_eq, Subgroup.mem_map_equiv, mem_binaryIcosahedral₁_iff,
    encode_diagAut_symm]
  rfl

theorem card_binaryIcosahedral₂ : Nat.card binaryIcosahedral₂ = 120 := by
  rw [binaryIcosahedral₂_eq, Subgroup.card_map_of_injective diagAut.injective,
    card_binaryIcosahedral₁]

theorem nonConjugateAt_of_lt {c : ℕ} (hc : c < 707281) : nonConjugateAt c = true := by
  have hd : c / 24389 < 29 := by omega
  have hc' : c % 24389 + 24389 * (c / 24389) = c := by omega
  have key : ∀ d < 29, nonConjugateRange d = true := by
    intro d hd
    interval_cases d
    exacts [nonConjugateRange_0, nonConjugateRange_1, nonConjugateRange_2, nonConjugateRange_3,
      nonConjugateRange_4, nonConjugateRange_5, nonConjugateRange_6, nonConjugateRange_7,
      nonConjugateRange_8, nonConjugateRange_9, nonConjugateRange_10, nonConjugateRange_11,
      nonConjugateRange_12, nonConjugateRange_13, nonConjugateRange_14, nonConjugateRange_15,
      nonConjugateRange_16, nonConjugateRange_17, nonConjugateRange_18, nonConjugateRange_19,
      nonConjugateRange_20, nonConjugateRange_21, nonConjugateRange_22, nonConjugateRange_23,
      nonConjugateRange_24, nonConjugateRange_25, nonConjugateRange_26, nonConjugateRange_27,
      nonConjugateRange_28]
  have := (allBelow_eq_true _ _).mp (key _ hd) (c % 24389) (Nat.mod_lt _ (by norm_num))
  rwa [hc'] at this

theorem not_conjugate (g : SpecialLinearGroup (Fin 2) (ZMod 29)) :
    binaryIcosahedral₁.map (MulAut.conj g).toMonoidHom ≠ binaryIcosahedral₂ := by
  intro h
  have hx : g * sl2x * g⁻¹ ∈ binaryIcosahedral₂ := by
    rw [← h]
    exact ⟨sl2x, Subgroup.subset_closure (by simp), by simp⟩
  have hy : g * sl2y * g⁻¹ ∈ binaryIcosahedral₂ := by
    rw [← h]
    exact ⟨sl2y, Subgroup.subset_closure (by simp), by simp⟩
  rw [mem_binaryIcosahedral₂_iff, encode_mul, encode_mul, encode_inv, encode_sl2x] at hx
  rw [mem_binaryIcosahedral₂_iff, encode_mul, encode_mul, encode_inv, encode_sl2y] at hy
  have := nonConjugateAt_of_lt (encode_digits g).2.2.2.2
  simp [nonConjugateAt, codeValid_encode, conjCode, hx, hy] at this

end B0100

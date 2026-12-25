module

public import B0015.Search.Layout

@[expose] public section

namespace B0015.Search

open B0015.Statements

variable {d : ℕ}

def bitsOf (d k : ℕ) : Vec d := fun i => k.testBit i.val

theorem binary_symm_apply (k : Fin (2^d)) (i : Fin d) :
    (binary d).symm k i = k.val.testBit i.val := by
  change finTwoEquiv (finFunctionFinEquiv.symm k i) = _
  have val : (finFunctionFinEquiv.symm k i).val = k.val / 2 ^ i.val % 2 := rfl
  rw [Nat.testBit_eq_decide_div_mod_eq, ← val]
  generalize finFunctionFinEquiv.symm k i = j
  obtain ⟨j, hj⟩ := j
  have cases : j = 0 ∨ j = 1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem binary_symm_eq (k : Fin (2^d)) : (binary d).symm k = bitsOf d k.val := by
  funext i
  exact binary_symm_apply k i

theorem binary_testBit (x : Vec d) (i : Fin d) :
    (binary d x).val.testBit i.val = x i := by
  rw [← binary_symm_apply, Equiv.symm_apply_apply]

theorem binary_bitsOf {k : ℕ} (hk : k < 2^d) : (binary d (bitsOf d k)).val = k := by
  rw [← binary_symm_eq ⟨k, hk⟩, Equiv.apply_symm_apply]

theorem bitsOf_binary (x : Vec d) : bitsOf d (binary d x).val = x := by
  funext i
  exact binary_testBit x i

theorem binary_lt (x : Vec d) : (binary d x).val < 2^d := (binary d x).isLt

theorem testBit_high (x : Vec d) {j : ℕ} (hj : d ≤ j) : (binary d x).val.testBit j = false :=
  Nat.testBit_lt_two_pow ((binary_lt x).trans_le (Nat.pow_le_pow_right (by norm_num) hj))

theorem binary_zero : (binary d (fun _ => false)).val = 0 := by
  have eq : (fun _ => false : Vec d) = bitsOf d 0 := by
    funext i
    simp [bitsOf]
  rw [eq, binary_bitsOf (Nat.two_pow_pos d)]

def dot (a b : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => dot a b j ^^ (a.testBit j && b.testBit j)

theorem partialXor_eq (coef x : Vec d) (j : ℕ) :
    partialXor coef x j = dot (binary d coef).val (binary d x).val j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [partialXor, dot, ih]
    congr 1
    by_cases hj : j < d
    · rw [dite_eq_left hj]
      have e1 := binary_testBit coef ⟨j, hj⟩
      have e2 := binary_testBit x ⟨j, hj⟩
      simp only at e1 e2
      rw [e1, e2]
    · rw [dite_eq_right hj, testBit_high coef (by omega)]
      rfl

theorem parity_eq (coef x : Vec d) :
    parity coef x = dot (binary d coef).val (binary d x).val d :=
  partialXor_eq coef x d

theorem dot_comm (a b j : ℕ) : dot a b j = dot b a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [dot, dot, ih, Bool.and_comm]

theorem cellIndex_val (ij : Cell d) :
    (cellIndex d ij).val = (binary d ij.2).val + 2^d * (binary d ij.1).val := rfl

theorem cellIndex_lt (ij : Cell d) : (cellIndex d ij).val < 2^d * 2^d := (cellIndex d ij).isLt

theorem cellIndex_div (ij : Cell d) : (cellIndex d ij).val / 2^d = (binary d ij.1).val := by
  rw [cellIndex_val, Nat.add_mul_div_left _ _ (Nat.two_pow_pos d),
    Nat.div_eq_of_lt (binary_lt _), Nat.zero_add]

theorem cellIndex_mod (ij : Cell d) : (cellIndex d ij).val % 2^d = (binary d ij.2).val := by
  rw [cellIndex_val, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (binary_lt _)]

theorem cellIndex_symm_fst (c : Fin (2^d * 2^d)) :
    (binary d ((cellIndex d).symm c).1).val = c.val / 2^d := by
  have h := cellIndex_div ((cellIndex d).symm c)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem cellIndex_symm_snd (c : Fin (2^d * 2^d)) :
    (binary d ((cellIndex d).symm c).2).val = c.val % 2^d := by
  have h := cellIndex_mod ((cellIndex d).symm c)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem div_lt_side {c : ℕ} (hc : c < 2^d * 2^d) : c / 2^d < 2^d :=
  Nat.div_lt_of_lt_mul hc

theorem cellIndex_symm (c : Fin (2^d * 2^d)) :
    (cellIndex d).symm c = (bitsOf d (c.val / 2^d), bitsOf d (c.val % 2^d)) := by
  refine Prod.ext ?_ ?_
  · rw [← bitsOf_binary ((cellIndex d).symm c).1, cellIndex_symm_fst]
  · rw [← bitsOf_binary ((cellIndex d).symm c).2, cellIndex_symm_snd]

theorem cellIndex_eq_iff (ij : Cell d) (a b : Vec d) :
    (a = ij.1 ∧ b = ij.2) ↔
      (cellIndex d ij).val = (binary d b).val + 2^d * (binary d a).val := by
  have pair : (cellIndex d (a, b)).val = (binary d b).val + 2^d * (binary d a).val := rfl
  rw [← pair, ← Fin.ext_iff, (cellIndex d).injective.eq_iff]
  obtain ⟨i, j⟩ := ij
  constructor
  · rintro ⟨rfl, rfl⟩
    rfl
  · intro h
    cases h
    exact ⟨rfl, rfl⟩

def tagRow (d t : ℕ) : ℕ := t / 2 / 2^d

def tagCol (d t : ℕ) : ℕ := t / 2 % 2^d

def tagSign (t : ℕ) : Bool := decide (t % 2 = 1)

theorem bitNat_lt (p : Bool) : bitNat p < 2 := by cases p <;> decide

theorem tagIndex_raw (t : Tag d) :
    (tagIndex d t).val =
      bitNat t.2.2 + 2 * (binary d t.2.1).val + 2^d * 2 * (binary d t.1).val := by
  obtain ⟨a, b, p⟩ := t
  cases p <;> rfl

theorem tagIndex_val (t : Tag d) :
    (tagIndex d t).val =
      bitNat t.2.2 + 2 * ((binary d t.2.1).val + 2^d * (binary d t.1).val) := by
  rw [tagIndex_raw]
  ring

theorem tagIndex_cell (ij : Cell d) (p : Bool) :
    (tagIndex d (ij.1, ij.2, p)).val = 2 * (cellIndex d ij).val + bitNat p := by
  rw [tagIndex_val, cellIndex_val]
  ring

theorem tagIndex_cell_false (ij : Cell d) :
    (tagIndex d (ij.1, ij.2, false)).val = 2 * (cellIndex d ij).val := by
  rw [tagIndex_cell]
  rfl

theorem tagIndex_cell_true (ij : Cell d) :
    (tagIndex d (ij.1, ij.2, true)).val = 2 * (cellIndex d ij).val + 1 := by
  rw [tagIndex_cell]
  rfl

theorem cellIndex_zero : (cellIndex d (zeroCell d)).val = 0 := by
  rw [cellIndex_val]
  simp only [zeroCell, binary_zero, Nat.mul_zero, Nat.add_zero]

theorem tagIndex_half (t : Tag d) :
    (tagIndex d t).val / 2 = (binary d t.2.1).val + 2^d * (binary d t.1).val := by
  rw [tagIndex_val]
  have := bitNat_lt t.2.2
  omega

theorem tagRow_eq (t : Tag d) : tagRow d (tagIndex d t).val = (binary d t.1).val := by
  rw [tagRow, tagIndex_half, Nat.add_mul_div_left _ _ (Nat.two_pow_pos d),
    Nat.div_eq_of_lt (binary_lt _), Nat.zero_add]

theorem tagCol_eq (t : Tag d) : tagCol d (tagIndex d t).val = (binary d t.2.1).val := by
  rw [tagCol, tagIndex_half, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (binary_lt _)]

theorem tagSign_eq (t : Tag d) : tagSign (tagIndex d t).val = t.2.2 := by
  obtain ⟨a, b, p⟩ := t
  rw [tagSign, tagIndex_val]
  cases p <;> simp [bitNat]

theorem width_eq (d : ℕ) : width d = 2 * (2^d * 2^d) := by
  unfold width
  ring

theorem tagRow_lt {t : ℕ} (ht : t < width d) : tagRow d t < 2^d := by
  rw [width_eq] at ht
  apply Nat.div_lt_of_lt_mul
  omega

theorem tagCol_lt (t : ℕ) : tagCol d t < 2^d := Nat.mod_lt _ (Nat.two_pow_pos d)

theorem tagIndex_symm (t : Fin (width d)) :
    (tagIndex d).symm t =
      (bitsOf d (tagRow d t.val), bitsOf d (tagCol d t.val), tagSign t.val) := by
  rw [Equiv.symm_apply_eq, Fin.ext_iff, tagIndex_val]
  show t.val = bitNat (tagSign t.val) + 2 * ((binary d (bitsOf d (tagCol d t.val))).val +
    2^d * (binary d (bitsOf d (tagRow d t.val))).val)
  rw [binary_bitsOf (tagCol_lt _), binary_bitsOf (tagRow_lt t.isLt)]
  have h1 := Nat.mod_add_div t.val 2
  have h2 := Nat.mod_add_div (t.val / 2) (2^d)
  have h3 : bitNat (tagSign t.val) = t.val % 2 := by
    unfold tagSign bitNat
    have := Nat.mod_lt t.val (show 0 < 2 by norm_num)
    by_cases h : t.val % 2 = 1
    · simp [h]
    · simp [h]
      omega
  rw [h3, tagCol, tagRow]
  omega

theorem tagIndex_symm_fst (t : Fin (width d)) :
    (binary d ((tagIndex d).symm t).1).val = tagRow d t.val := by
  have h := tagRow_eq ((tagIndex d).symm t)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem tagIndex_symm_col (t : Fin (width d)) :
    (binary d ((tagIndex d).symm t).2.1).val = tagCol d t.val := by
  have h := tagCol_eq ((tagIndex d).symm t)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem tagIndex_symm_sign (t : Fin (width d)) :
    ((tagIndex d).symm t).2.2 = tagSign t.val := by
  have h := tagSign_eq ((tagIndex d).symm t)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

def codeBitAt (d a b : ℕ) (p : Bool) (r : ℕ) : Bool :=
  p ^^ (dot (r / 2^d) a d ^^ dot (r % 2^d) b d)

theorem codeBit_eq (t : Tag d) (ij : Cell d) :
    codeBit t ij =
      codeBitAt d (binary d t.1).val (binary d t.2.1).val t.2.2 (cellIndex d ij).val := by
  rw [codeBit, codeBitAt, cellIndex_div, cellIndex_mod, parity_eq, parity_eq]

end B0015.Search

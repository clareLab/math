module

public import B0050.Rank
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace B0050

open Matrix

theorem finRotate_val (n : ℕ) (x : Fin n) :
    (finRotate n x).val = if x.val + 1 < n then x.val + 1 else 0 := by
  cases n with
  | zero => exact x.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : x = Fin.last n
    · rw [ite_eq_left h, ite_eq_right (by rw [h, Fin.val_last]; omega)]
    · rw [ite_eq_right h, ite_eq_left (by have := Fin.val_lt_last h; omega)]

variable (m : ℕ) (F : Type*) [Field F]

def shiftMatrix : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => if i = finRotate (2 * m) j then 1 else 0

def unipotentMatrix : Matrix (Fin (2 * m)) (Fin (2 * m)) F :=
  Matrix.of fun i j => (if i = j then 1 else 0) + if j.val < m ∧ i.val = j.val + m then 1 else 0

def unitVector (i : ℕ) : Fin (2 * m) → F :=
  fun p => if p.val = i then 1 else 0

theorem mulVec_unitVector (M : Matrix (Fin (2 * m)) (Fin (2 * m)) F) {i : ℕ} (hi : i < 2 * m)
    (p : Fin (2 * m)) : (M *ᵥ unitVector m F i) p = M p ⟨i, hi⟩ := by
  rw [show unitVector m F i = Pi.single ⟨i, hi⟩ 1 from funext fun q => by
    rw [unitVector, Pi.single_apply]
    exact if_congr (by simp [Fin.ext_iff]) rfl rfl, mulVec_single_one]
  rfl

theorem shiftMatrix_mulVec {i : ℕ} (hi : i < 2 * m) :
    shiftMatrix m F *ᵥ unitVector m F i =
      unitVector m F (if i + 1 < 2 * m then i + 1 else 0) := by
  funext p
  rw [mulVec_unitVector m F _ hi, shiftMatrix, of_apply]
  simp only [unitVector, Fin.ext_iff, finRotate_val]

theorem shiftMatrix_pow_mulVec {i : ℕ} (hi : i < 2 * m) (L : ℕ) (hL : L ≤ 2 * m) :
    shiftMatrix m F ^ L *ᵥ unitVector m F i =
      unitVector m F (if i + L < 2 * m then i + L else i + L - 2 * m) := by
  induction L with
  | zero => simp [hi]
  | succ L ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega),
      shiftMatrix_mulVec m F (by split_ifs <;> omega)]
    exact congrArg (fun k => unitVector m F k) (by split_ifs <;> omega)

theorem unipotentMatrix_mulVec {i : ℕ} (hi : i < 2 * m) :
    unipotentMatrix m F *ᵥ unitVector m F i =
      unitVector m F i + if i < m then unitVector m F (i + m) else 0 := by
  funext p
  rw [mulVec_unitVector m F _ hi, unipotentMatrix, of_apply]
  simp only [unitVector, Fin.ext_iff, Pi.add_apply, ite_apply, Pi.zero_apply]
  split_ifs <;> first | rfl | (simp; done) | omega

theorem commutator_pow_mulVec {i : ℕ} (hi : i < 2 * m) :
    (shiftMatrix m F ^ m * unipotentMatrix m F - unipotentMatrix m F * shiftMatrix m F ^ m) *ᵥ
        unitVector m F i = (if i < m then 1 else -1 : F) • unitVector m F i := by
  have hA : ∀ k, k < 2 * m → shiftMatrix m F ^ m *ᵥ unitVector m F k =
      unitVector m F (if k < m then k + m else k - m) := fun k hk => by
    rw [shiftMatrix_pow_mulVec m F hk m (by omega)]
    exact congrArg (fun k => unitVector m F k) (by split_ifs <;> omega)
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, unipotentMatrix_mulVec m F hi, hA i hi]
  by_cases h : i < m
  · have h1 : ¬i + m < m := by omega
    simp only [h, ↓reduceIte]
    rw [mulVec_add, hA i hi, hA (i + m) (by omega),
      unipotentMatrix_mulVec m F (show i + m < 2 * m by omega)]
    simp only [h, h1, ↓reduceIte, Nat.add_sub_cancel, one_smul, add_zero]
    abel
  · have h1 : i - m < m := by omega
    simp only [h, ↓reduceIte, add_zero]
    rw [hA i hi, unipotentMatrix_mulVec m F (show i - m < 2 * m by omega)]
    simp only [h, h1, ↓reduceIte, Nat.sub_add_cancel (show m ≤ i by omega), neg_one_smul]
    abel

theorem commutator_mulVec {i : ℕ} (hi : i < 2 * m) :
    (shiftMatrix m F * unipotentMatrix m F - unipotentMatrix m F * shiftMatrix m F) *ᵥ
        unitVector m F i =
      (if i + 1 = m then unitVector m F 0 else 0) -
        (if i + 1 = 2 * m then unitVector m F m else 0) := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, unipotentMatrix_mulVec m F hi,
    shiftMatrix_mulVec m F hi]
  rcases (show i + 1 < m ∨ i + 1 = m ∨ (m ≤ i ∧ i + 1 < 2 * m) ∨ i + 1 = 2 * m by omega)
    with h | h | h | h <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, mulVec_add, shiftMatrix_mulVec,
      unipotentMatrix_mulVec, add_zero, show i + 1 + m = i + m + 1 by omega] <;>
    simp

theorem commutator_apply (i j : Fin (2 * m)) :
    (shiftMatrix m F * unipotentMatrix m F - unipotentMatrix m F * shiftMatrix m F) i j =
      (if i.val = 0 ∧ j.val + 1 = m then 1 else 0) -
        (if i.val = m ∧ j.val + 1 = 2 * m then 1 else 0) := by
  refine (mulVec_unitVector m F _ j.isLt i).symm.trans ?_
  rw [commutator_mulVec m F j.isLt]
  simp only [Pi.sub_apply, ite_apply, Pi.zero_apply, unitVector]
  split_ifs <;> first | (simp; done) | omega

theorem le_rank_sub_of_commute (X : Matrix (Fin (2 * m)) (Fin (2 * m)) F)
    (hX : shiftMatrix m F * X = X * shiftMatrix m F) : m ≤ (unipotentMatrix m F - X).rank := by
  have hc : shiftMatrix m F ^ m * X = X * shiftMatrix m F ^ m := (Commute.pow_left hX m).eq
  have he : shiftMatrix m F ^ m * (unipotentMatrix m F - X) -
      (unipotentMatrix m F - X) * shiftMatrix m F ^ m =
      shiftMatrix m F ^ m * unipotentMatrix m F - unipotentMatrix m F * shiftMatrix m F ^ m := by
    rw [mul_sub, sub_mul, hc]
    abel
  have h2 := rank_commutator_le (shiftMatrix m F ^ m) (unipotentMatrix m F - X)
  rw [he] at h2
  have hcard := card_le_rank_of_cols
    (shiftMatrix m F ^ m * unipotentMatrix m F - unipotentMatrix m F * shiftMatrix m F ^ m)
    id id (fun q => if q.val < m then 1 else -1) Function.injective_id
    (fun q => by
      split_ifs
      exacts [one_ne_zero, neg_ne_zero.mpr one_ne_zero])
    (fun q p => by
      simp only [id_eq]
      refine (mulVec_unitVector m F _ q.isLt p).symm.trans ?_
      rw [commutator_pow_mulVec m F q.isLt, Pi.smul_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq
        simp [unitVector]
      · have h : p.val ≠ q.val := fun h => hpq (Fin.ext h)
        simp [unitVector, hpq, h])
  rw [Fintype.card_fin] at hcard
  omega

def shiftUnipotent : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F :=
  fromBlocks (shiftMatrix m F) 0 0 (unipotentMatrix m F)

def unipotentShift : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F :=
  fromBlocks (unipotentMatrix m F) 0 0 (shiftMatrix m F)

theorem blockCommutator_eq :
    shiftUnipotent m F * unipotentShift m F - unipotentShift m F * shiftUnipotent m F =
      fromBlocks (shiftMatrix m F * unipotentMatrix m F - unipotentMatrix m F * shiftMatrix m F)
        0 0 (-(shiftMatrix m F * unipotentMatrix m F -
          unipotentMatrix m F * shiftMatrix m F)) := by
  ext (i | i) (j | j) <;>
    simp [shiftUnipotent, unipotentShift, fromBlocks_multiply, Matrix.sub_apply]

theorem blockCommutator_rank (hm : 1 ≤ m) :
    (shiftUnipotent m F * unipotentShift m F - unipotentShift m F * shiftUnipotent m F).rank =
      4 := by
  rw [blockCommutator_eq]
  generalize hCdef : shiftMatrix m F * unipotentMatrix m F -
      unipotentMatrix m F * shiftMatrix m F = C
  have hC : ∀ i j, C i j = (if i.val = 0 ∧ j.val + 1 = m then 1 else 0) -
      (if i.val = m ∧ j.val + 1 = 2 * m then 1 else 0) := by
    subst hCdef
    exact commutator_apply m F
  have hC1 : ∀ i : Fin (2 * m), C i ⟨m - 1, by omega⟩ = if i.val = 0 then 1 else 0 := by
    intro i
    rw [hC]
    split_ifs <;> simp_all
  have hC2 : ∀ i : Fin (2 * m), C i ⟨2 * m - 1, by omega⟩ = if i.val = m then -1 else 0 := by
    intro i
    rw [hC]
    split_ifs <;> simp_all <;> omega
  have hC0 : ∀ i j : Fin (2 * m), j.val + 1 ≠ m → j.val + 1 ≠ 2 * m → C i j = 0 := by
    intro i j h1 h2
    rw [hC]
    simp [h1, h2]
  have hn1 : ∀ (p : Prop) [Decidable p], -(if p then (1 : F) else 0) = if p then -1 else 0 :=
    fun p _ => by split_ifs <;> simp
  have hn2 : ∀ (p : Prop) [Decidable p], -(if p then (-1 : F) else 0) = if p then 1 else 0 :=
    fun p _ => by split_ifs <;> simp
  let c : Bool × Bool → Fin (2 * m) ⊕ Fin (2 * m) := fun t =>
    (if t.1 then Sum.inl else Sum.inr) (if t.2 then ⟨m - 1, by omega⟩ else ⟨2 * m - 1, by omega⟩)
  let s : Bool × Bool → Fin (2 * m) ⊕ Fin (2 * m) := fun t =>
    (if t.1 then Sum.inl else Sum.inr) (if t.2 then ⟨0, by omega⟩ else ⟨m, by omega⟩)
  refine le_antisymm ?_ ?_
  · refine (rank_le_card_of_cols _ (Finset.univ.image c) fun j hj => ?_).trans
      (Finset.card_image_le.trans (by simp))
    have hne : ∀ t, c t ≠ j := fun t ht => hj (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, ht⟩)
    rcases j with j | j
    · have h1 : j.val + 1 ≠ m := fun h => hne (true, true) (by simp [c, Fin.ext_iff]; omega)
      have h2 : j.val + 1 ≠ 2 * m := fun h => hne (true, false) (by simp [c, Fin.ext_iff]; omega)
      funext i
      rcases i with i | i <;> simp [Matrix.col_apply, hC0 i j h1 h2]
    · have h1 : j.val + 1 ≠ m := fun h => hne (false, true) (by simp [c, Fin.ext_iff]; omega)
      have h2 : j.val + 1 ≠ 2 * m := fun h => hne (false, false) (by simp [c, Fin.ext_iff]; omega)
      funext i
      rcases i with i | i <;> simp [Matrix.col_apply, hC0 i j h1 h2]
  · have := card_le_rank_of_cols (fromBlocks C 0 0 (-C)) c s
      (fun t => if t.1 = t.2 then 1 else -1)
      (by rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> simp [s, Fin.ext_iff] at h ⊢ <;> omega)
      (by rintro ⟨_ | _, _ | _⟩ <;> simp)
      (by rintro ⟨_ | _, _ | _⟩ (i | i) <;> simp [c, s, hC1, hC2, hn1, hn2, Fin.ext_iff])
    simpa using this

theorem le_rank_sub_of_commute_shiftUnipotent
    (B' : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F)
    (h : shiftUnipotent m F * B' = B' * shiftUnipotent m F) :
    m ≤ (unipotentShift m F - B').rank := by
  have h11 : shiftMatrix m F * B'.toBlocks₁₁ = B'.toBlocks₁₁ * shiftMatrix m F := by
    ext i j
    have := congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, shiftUnipotent, Matrix.toBlocks₁₁] using this
  refine (le_rank_sub_of_commute m F _ h11).trans (le_of_eq_of_le ?_
    (rank_submatrix_le (unipotentShift m F - B') Sum.inl Sum.inl))
  congr 1

theorem le_rank_sub_of_commute_unipotentShift
    (A' : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) F)
    (h : A' * unipotentShift m F = unipotentShift m F * A') :
    m ≤ (shiftUnipotent m F - A').rank := by
  have h22 : shiftMatrix m F * A'.toBlocks₂₂ = A'.toBlocks₂₂ * shiftMatrix m F := by
    ext i j
    have := congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, unipotentShift, Matrix.toBlocks₂₂] using
      this.symm
  refine (le_rank_sub_of_commute m F _ h22).trans (le_of_eq_of_le ?_
    (rank_submatrix_le (shiftUnipotent m F - A') Sum.inr Sum.inr))
  congr 1

end B0050

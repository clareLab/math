module

public import B0044.Rank
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

namespace B0044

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

section

variable (m : ℕ) (F : Type*) [Field F]

def shiftMatrix : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
  Matrix.of fun p q => if p = (finRotate (2 * m) q.1, q.2) then 1 else 0

def perturbedShiftMatrix : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F :=
  Matrix.of fun p q => (if p = (q.1, finRotate m q.2) then 1 else 0) +
    if q.2.val + 1 = m ∧ q.1.val < m ∧ p.1.val = q.1.val + m ∧ p.2.val = 0 then 1 else 0

def unitVector (i j : ℕ) : Fin (2 * m) × Fin m → F :=
  fun p => if p.1.val = i ∧ p.2.val = j then 1 else 0

theorem mulVec_unitVector (M : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F)
    {i j : ℕ} (hi : i < 2 * m) (hj : j < m) (p : Fin (2 * m) × Fin m) :
    (M *ᵥ unitVector m F i j) p = M p (⟨i, hi⟩, ⟨j, hj⟩) := by
  rw [show unitVector m F i j = Pi.single (⟨i, hi⟩, ⟨j, hj⟩) 1 from funext fun q => by
    rw [unitVector, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff, Fin.ext_iff]) rfl rfl, mulVec_single_one]
  rfl

theorem shiftMatrix_mulVec {i j : ℕ} (hi : i < 2 * m) (hj : j < m) :
    shiftMatrix m F *ᵥ unitVector m F i j =
      unitVector m F (if i + 1 < 2 * m then i + 1 else 0) j := by
  funext p
  rw [mulVec_unitVector m F _ hi hj, shiftMatrix, of_apply]
  simp only [unitVector, Prod.ext_iff, Fin.ext_iff, finRotate_val]

theorem perturbedShiftMatrix_mulVec {i j : ℕ} (hi : i < 2 * m) (hj : j < m) :
    perturbedShiftMatrix m F *ᵥ unitVector m F i j =
      if j + 1 < m then unitVector m F i (j + 1)
      else unitVector m F i 0 + if i < m then unitVector m F (i + m) 0 else 0 := by
  funext p
  rw [mulVec_unitVector m F _ hi hj, perturbedShiftMatrix, of_apply]
  simp only [unitVector, Prod.ext_iff, Fin.ext_iff, finRotate_val, Pi.add_apply, Pi.zero_apply,
    ite_apply]
  split_ifs <;> first | rfl | (simp; done) | omega

theorem shiftMatrix_pow_mulVec {i j : ℕ} (hi : i < 2 * m) (hj : j < m) (L : ℕ)
    (hL : L ≤ 2 * m) :
    shiftMatrix m F ^ L *ᵥ unitVector m F i j =
      unitVector m F (if i + L < 2 * m then i + L else i + L - 2 * m) j := by
  induction L with
  | zero => simp [hi]
  | succ L ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (by omega),
      shiftMatrix_mulVec m F (by split_ifs <;> omega) hj]
    exact congrArg (fun k => unitVector m F k j) (by split_ifs <;> omega)

theorem perturbedShiftMatrix_pow_mulVec_of_lt {i j L : ℕ} (hi : i < 2 * m) (hjL : j + L < m) :
    perturbedShiftMatrix m F ^ L *ᵥ unitVector m F i j = unitVector m F i (j + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    show _ = unitVector m F i (j + L + 1)
    rw [pow_succ', ← mulVec_mulVec, ih (by omega),
      perturbedShiftMatrix_mulVec m F hi (by omega), ite_eq_left (by omega)]

theorem perturbedShiftMatrix_pow_mulVec {i j : ℕ} (hi : i < 2 * m) (hj : j < m) :
    perturbedShiftMatrix m F ^ m *ᵥ unitVector m F i j =
      unitVector m F i j + if i < m then unitVector m F (i + m) j else 0 := by
  have hpow : perturbedShiftMatrix m F ^ m =
      perturbedShiftMatrix m F ^ j * perturbedShiftMatrix m F *
        perturbedShiftMatrix m F ^ (m - 1 - j) := by
    rw [← pow_succ, ← pow_add]
    exact congrArg _ (by omega)
  rw [hpow, ← mulVec_mulVec, ← mulVec_mulVec,
    perturbedShiftMatrix_pow_mulVec_of_lt m F hi (show j + (m - 1 - j) < m by omega),
    perturbedShiftMatrix_mulVec m F hi (by omega), ite_eq_right (by omega), mulVec_add,
    perturbedShiftMatrix_pow_mulVec_of_lt m F hi (show 0 + j < m by omega), zero_add]
  by_cases h : i < m
  · rw [ite_eq_left h, ite_eq_left h,
      perturbedShiftMatrix_pow_mulVec_of_lt m F (show i + m < 2 * m by omega)
        (show 0 + j < m by omega), zero_add]
  · rw [ite_eq_right h, ite_eq_right h, mulVec_zero]

theorem commutator_pow_mulVec {i j : ℕ} (hi : i < 2 * m) (hj : j < m) :
    (shiftMatrix m F ^ m * perturbedShiftMatrix m F ^ m -
        perturbedShiftMatrix m F ^ m * shiftMatrix m F ^ m) *ᵥ unitVector m F i j =
      (if i < m then 1 else -1 : F) • unitVector m F i j := by
  have hA : ∀ k, k < 2 * m → shiftMatrix m F ^ m *ᵥ unitVector m F k j =
      unitVector m F (if k < m then k + m else k - m) j := fun k hk => by
    rw [shiftMatrix_pow_mulVec m F hk hj m (by omega)]
    exact congrArg (fun k => unitVector m F k j) (by split_ifs <;> omega)
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, perturbedShiftMatrix_pow_mulVec m F hi hj,
    hA i hi]
  by_cases h : i < m
  · have h1 : ¬i + m < m := by omega
    simp only [h, ↓reduceIte]
    rw [mulVec_add, hA i hi, hA (i + m) (by omega),
      perturbedShiftMatrix_pow_mulVec m F (show i + m < 2 * m by omega) hj]
    simp only [h, h1, ↓reduceIte, Nat.add_sub_cancel, one_smul, add_zero]
    abel
  · have h1 : i - m < m := by omega
    simp only [h, ↓reduceIte, add_zero]
    rw [hA i hi, perturbedShiftMatrix_pow_mulVec m F (show i - m < 2 * m by omega) hj]
    simp only [h, h1, ↓reduceIte, Nat.sub_add_cancel (show m ≤ i by omega), neg_one_smul]
    abel

theorem commutator_mulVec {i j : ℕ} (hi : i < 2 * m) (hj : j < m) :
    (shiftMatrix m F * perturbedShiftMatrix m F - perturbedShiftMatrix m F * shiftMatrix m F) *ᵥ
        unitVector m F i j =
      (if j + 1 = m ∧ i + 1 = m then unitVector m F 0 0 else 0) -
        (if j + 1 = m ∧ i + 1 = 2 * m then unitVector m F m 0 else 0) := by
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    perturbedShiftMatrix_mulVec m F hi hj, shiftMatrix_mulVec m F hi hj]
  by_cases hjm : j + 1 < m
  · rw [ite_eq_left hjm, shiftMatrix_mulVec m F hi hjm,
      perturbedShiftMatrix_mulVec m F (by split_ifs <;> omega) hj, ite_eq_left hjm, sub_self,
      ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
  · have hj1 : j + 1 = m := by omega
    rcases (show i + 1 < m ∨ i + 1 = m ∨ (m ≤ i ∧ i + 1 < 2 * m) ∨ i + 1 = 2 * m by omega)
      with h | h | h | h
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, mulVec_add,
        shiftMatrix_mulVec, perturbedShiftMatrix_mulVec]
      rw [show i + 1 + m = i + m + 1 by omega]
      simp
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, mulVec_add,
        shiftMatrix_mulVec, perturbedShiftMatrix_mulVec, add_zero]
      simp
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, shiftMatrix_mulVec,
        perturbedShiftMatrix_mulVec, add_zero]
      simp
    · simp (disch := omega) only [ite_eq_left, ite_eq_right, shiftMatrix_mulVec,
        perturbedShiftMatrix_mulVec, add_zero]
      simp

theorem shift_rank_sum (hm : 1 ≤ m)
    (A' B' : Matrix (Fin (2 * m) × Fin m) (Fin (2 * m) × Fin m) F) (hc : A' * B' = B' * A') :
    m ≤ (shiftMatrix m F - A').rank + (perturbedShiftMatrix m F - B').rank := by
  have hb := rank_commutator_pow_le (shiftMatrix m F) (perturbedShiftMatrix m F) A' B' hc m
  set C := shiftMatrix m F ^ m * perturbedShiftMatrix m F ^ m -
    perturbedShiftMatrix m F ^ m * shiftMatrix m F ^ m with hC
  have hcard := card_le_rank_of_cols C
    id id (fun q => if q.1.val < m then 1 else -1) Function.injective_id
    (fun q => by
      split_ifs
      exacts [one_ne_zero, neg_ne_zero.mpr one_ne_zero])
    (fun q p => by
      simp only [id_eq]
      refine (mulVec_unitVector m F C q.1.isLt q.2.isLt p).symm.trans ?_
      rw [hC, commutator_pow_mulVec m F q.1.isLt q.2.isLt, Pi.smul_apply, smul_eq_mul]
      by_cases hpq : p = q
      · subst hpq
        simp [unitVector]
      · have h : ¬(p.1.val = q.1.val ∧ p.2.val = q.2.val) := fun h =>
          hpq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
        simp [unitVector, hpq, h])
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  exact Nat.le_of_mul_le_mul_left (by nlinarith) (show 0 < 2 * m by omega)

theorem shift_commutator_rank (hm : 1 ≤ m) :
    (shiftMatrix m F * perturbedShiftMatrix m F -
      perturbedShiftMatrix m F * shiftMatrix m F).rank = 2 := by
  have hent : ∀ p q, (shiftMatrix m F * perturbedShiftMatrix m F -
      perturbedShiftMatrix m F * shiftMatrix m F) p q =
      unitVector m F 0 0 p * unitVector m F (m - 1) (m - 1) q +
        (-unitVector m F m 0) p * unitVector m F (2 * m - 1) (m - 1) q := by
    intro p q
    refine (mulVec_unitVector m F (shiftMatrix m F * perturbedShiftMatrix m F -
      perturbedShiftMatrix m F * shiftMatrix m F) q.1.isLt q.2.isLt p).symm.trans ?_
    rw [commutator_mulVec m F q.1.isLt q.2.isLt]
    simp only [Pi.sub_apply, Pi.neg_apply, ite_apply, Pi.zero_apply, unitVector]
    split_ifs <;> first | (simp; done) | omega
  refine le_antisymm ?_ ?_
  · have h1 := rank_le_one_of_eq_mul
      (Matrix.of fun p q => unitVector m F 0 0 p * unitVector m F (m - 1) (m - 1) q)
      (unitVector m F 0 0) (unitVector m F (m - 1) (m - 1)) (fun _ _ => rfl)
    have h2 := rank_le_one_of_eq_mul
      (Matrix.of fun p q => (-unitVector m F m 0) p * unitVector m F (2 * m - 1) (m - 1) q)
      (-unitVector m F m 0) (unitVector m F (2 * m - 1) (m - 1)) (fun _ _ => rfl)
    rw [show shiftMatrix m F * perturbedShiftMatrix m F -
        perturbedShiftMatrix m F * shiftMatrix m F =
      (Matrix.of fun p q => unitVector m F 0 0 p * unitVector m F (m - 1) (m - 1) q) +
        Matrix.of fun p q => (-unitVector m F m 0) p * unitVector m F (2 * m - 1) (m - 1) q
      from Matrix.ext fun p q => hent p q]
    exact (rank_add_le _ _).trans (by omega)
  · have := card_le_rank_of_cols
      (shiftMatrix m F * perturbedShiftMatrix m F - perturbedShiftMatrix m F * shiftMatrix m F)
      (fun b : Bool => if b then ((⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩) : Fin (2 * m) × Fin m)
        else (⟨2 * m - 1, by omega⟩, ⟨m - 1, by omega⟩))
      (fun b => if b then (⟨0, by omega⟩, ⟨0, by omega⟩) else (⟨m, by omega⟩, ⟨0, by omega⟩))
      (fun b => if b then 1 else -1)
      (by
        intro a b h
        cases a <;> cases b <;> simp_all [Prod.ext_iff, Fin.ext_iff] <;> omega)
      (by intro b; cases b <;> simp)
      (by
        intro b p
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [hent] <;>
          simp only [unitVector, Prod.ext_iff, Fin.ext_iff, Pi.neg_apply] <;>
          split_ifs <;> first | (simp; done) | omega | simp_all)
    simpa using this

end

end B0044

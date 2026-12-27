module

public import B0073.Pairing.PowerSum
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

@[expose] public section

namespace B0073

def twistedMonomialMatrix {F : Type*} [Field F] (s d : ℕ) (c : Fin d → (Fin d → F) → F) :
    Matrix (Fin d → F) (Fin d → Fin s × Fin s) F :=
  Matrix.of fun z ab => ∏ i, (z i ^ s) ^ (ab i).1.val * (c i z - z i) ^ (ab i).2.val

def kroneckerPairingMatrix (F : Type*) [Field F] (s d : ℕ) :
    Matrix (Fin d → Fin s × Fin s) (Fin d → Fin s × Fin s) F :=
  Matrix.of fun ab ab' => ∏ i,
    pairingSum F s ((ab i).1.val + (ab' i).1.val) ((ab i).2.val + (ab' i).2.val)

open Finset

theorem sum_prod_of_triangular {R : Type*} [CommRing R] [Fintype R] :
    ∀ (d : ℕ) (c : Fin d → (Fin d → R) → R) (g : Fin d → R → R → R) (P : Fin d → R),
      (∀ i z z', (∀ j, j < i → z j = z' j) → c i z = c i z') →
      (∀ i w, ∑ t, g i t w = P i) →
      ∑ z : Fin d → R, ∏ i, g i (z i) (c i z) = ∏ i, P i
  | 0, c, g, P, _, _ => by simp
  | d + 1, c, g, P, hc, hg => by
    rw [← (Fin.consEquiv fun _ : Fin (d + 1) => R).sum_comp, Fintype.sum_prod_type]
    have h0 : ∀ t (z' : Fin d → R), c 0 (Fin.cons t z') = c 0 0 := fun t z' =>
      hc 0 _ _ fun j hj => absurd hj (Fin.not_lt_zero j)
    have ih : ∀ t, ∑ z' : Fin d → R, ∏ i : Fin d, g i.succ (z' i) (c i.succ (Fin.cons t z')) =
        ∏ i : Fin d, P i.succ := fun t =>
      sum_prod_of_triangular d (fun i z' => c i.succ (Fin.cons t z')) (fun i => g i.succ)
        (fun i => P i.succ)
        (fun i z z' h => hc _ _ _ fun j hj => by
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
            simp only [Fin.cons_succ]
            exact h j (Fin.succ_lt_succ_iff.mp hj))
        (fun i w => hg _ _)
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, h0]
    simp_rw [← mul_sum, ih, ← sum_mul, hg]

variable {F : Type*} [Field F]

theorem transpose_mul_twistedMonomialMatrix [Fintype F] {s d : ℕ}
    (hs : ∃ e, 0 < e ∧ s = ringChar F ^ e)
    (hq : Fintype.card F = s ^ 2) (c : Fin d → (Fin d → F) → F)
    (hc : ∀ i z z', (∀ j, j < i → z j = z' j) → c i z = c i z') :
    (twistedMonomialMatrix s d c).transpose * twistedMonomialMatrix s d c =
      kroneckerPairingMatrix F s d := by
  ext α γ
  simp only [Matrix.mul_apply, Matrix.transpose_apply, twistedMonomialMatrix,
    kroneckerPairingMatrix, Matrix.of_apply]
  simp_rw [← prod_mul_distrib]
  refine sum_prod_of_triangular d c
    (fun i t w => (t ^ s) ^ (α i).1.val * (w - t) ^ (α i).2.val *
      ((t ^ s) ^ (γ i).1.val * (w - t) ^ (γ i).2.val))
    (fun i => pairingSum F s ((α i).1.val + (γ i).1.val) ((α i).2.val + (γ i).2.val)) hc ?_
  intro i w
  have h1 := (α i).1.isLt
  have h2 := (α i).2.isLt
  have h3 := (γ i).1.isLt
  have h4 := (γ i).2.isLt
  rw [← sum_frobenius_pow_mul_sub_pow hs hq (by omega) (by omega) w]
  refine sum_congr rfl fun t _ => ?_
  rw [pow_add, pow_add]
  ring

variable (F) in
def inversePairingEntry (s : ℕ) (x b : Fin s × Fin s) : F :=
  (if x.1.val = 0 ∧ x.2.val = 0 ∧ b.1.val = 0 ∧ b.2.val = 0 then 1 else 0) -
    if b = (x.1.rev, x.2.rev) then 1 else 0

variable (F) in
def inversePairingMatrix (s d : ℕ) :
    Matrix (Fin d → Fin s × Fin s) (Fin d → Fin s × Fin s) F :=
  Matrix.of fun α γ => ∏ i, inversePairingEntry F s (α i) (γ i)

theorem sum_inversePairingEntry_mul {s : ℕ} (hs : 2 ≤ s) (x y : Fin s × Fin s) :
    ∑ b, inversePairingEntry F s x b * pairingSum F s (b.1.val + y.1.val) (b.2.val + y.2.val) =
      if x = y then 1 else 0 := by
  classical
  have h0 : 0 < s := by omega
  simp only [inversePairingEntry, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true]
  rw [sum_eq_single (⟨0, h0⟩, ⟨0, h0⟩)]
  · obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    have := x1.isLt
    have := x2.isLt
    have := y1.isLt
    have := y2.isLt
    simp only [pairingSum, Fin.val_rev, Prod.mk.injEq, Fin.ext_iff, and_true]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · intro b _ hb
    rw [ite_eq_right]
    rintro ⟨-, -, hb1, hb2⟩
    exact hb (Prod.ext (Fin.ext hb1) (Fin.ext hb2))
  · intro h
    exact absurd (mem_univ _) h

theorem inversePairingMatrix_mul {s d : ℕ} (hs : 2 ≤ s) :
    inversePairingMatrix F s d * kroneckerPairingMatrix F s d = 1 := by
  classical
  ext α γ
  simp only [Matrix.mul_apply, inversePairingMatrix, kroneckerPairingMatrix, Matrix.of_apply,
    Matrix.one_apply]
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => inversePairingEntry F s (α i) b *
    pairingSum F s (b.1.val + (γ i).1.val) (b.2.val + (γ i).2.val))]
  simp_rw [sum_inversePairingEntry_mul hs]
  rw [prod_boole]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (funext fun i => h1 i (mem_univ _)) h2
  · exact absurd (fun i _ => h2 ▸ rfl) h1
  · rfl

end B0073

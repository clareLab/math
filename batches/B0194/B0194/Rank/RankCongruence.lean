module

public import B0194.Rank.RankLimit
public import Mathlib.RingTheory.Congruence.Defs

@[expose] public noncomputable section

namespace B0194.SylvesterRank

open Matrix

variable {R : Type*} [Ring R] (ρ : SylvesterRank R) {m n : ℕ}

theorem rank_add_le (A B : Mat R m n) : ρ.rank (A + B) ≤ ρ.rank A + ρ.rank B := by
  let L : Matrix (Fin m) (Fin m ⊕ Fin m) R := fromCols 1 1
  let U : Matrix (Fin n ⊕ Fin n) (Fin n) R := fromRows 1 1
  have he : L * fromBlocks A 0 0 B * U = A + B := by
    unfold L U
    rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
    simp
  have h := (ρ.rankOf_mul_le_left (L * fromBlocks A 0 0 B) U).trans
    (ρ.rankOf_mul_le_right L _)
  rwa [he, ρ.rankOf_fromBlocks_diagonal, ρ.rankOf_fin, ρ.rankOf_fin, ρ.rankOf_fin] at h

theorem rank_add_eq_zero {A B : Mat R m n} (ha : ρ.rank A = 0) (hb : ρ.rank B = 0) :
    ρ.rank (A + B) = 0 :=
  le_antisymm ((ρ.rank_add_le _ _).trans_eq (by rw [ha, hb, add_zero])) (ρ.rank_nonneg _)

theorem rank_sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → Mat R m n)
    (h : ∀ i ∈ s, ρ.rank (f i) = 0) : ρ.rank (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, ρ.rank_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ρ.rank_add_eq_zero (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

def scalarRank (x : R) : ℝ := ρ.rank (of fun (_ _ : Fin 1) => x)

theorem scalarRank_zero : ρ.scalarRank 0 = 0 := ρ.rank_zero 1 1

theorem scalarRank_one : ρ.scalarRank 1 = 1 := by
  unfold scalarRank
  convert ρ.rank_one using 2
  ext i j
  simp [Matrix.one_apply, Subsingleton.elim i j]

theorem scalarRank_add_zero {x y : R} (hx : ρ.scalarRank x = 0)
    (hy : ρ.scalarRank y = 0) : ρ.scalarRank (x + y) = 0 :=
  ρ.rank_add_eq_zero hx hy

theorem scalarRank_mul_le (x y : R) :
    ρ.scalarRank (x * y) ≤ ρ.scalarRank x ∧ ρ.scalarRank (x * y) ≤ ρ.scalarRank y := by
  have he : (of fun (_ _ : Fin 1) => x * y) =
      (of fun (_ _ : Fin 1) => x) * (of fun (_ _ : Fin 1) => y) := by
    ext
    simp [Matrix.mul_apply]
  unfold scalarRank
  rw [he]
  exact ⟨ρ.rank_mul_le_left _ _, ρ.rank_mul_le_right _ _⟩

theorem scalarRank_neg_zero {x : R} (hx : ρ.scalarRank x = 0) : ρ.scalarRank (-x) = 0 := by
  rw [← neg_one_mul]
  exact le_antisymm ((ρ.scalarRank_mul_le _ _).2.trans_eq hx) (ρ.rank_nonneg _)

def rankCongruence : RingCon R where
  r x y := ρ.scalarRank (x - y) = 0
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h k => ?_⟩
    · rw [sub_self, ρ.scalarRank_zero]
    · rw [← neg_sub]
      exact ρ.scalarRank_neg_zero h
    · rw [← sub_add_sub_cancel x y z]
      exact ρ.scalarRank_add_zero h k
  add' := by
    intro x y z w h k
    rw [add_sub_add_comm]
    exact ρ.scalarRank_add_zero h k
  mul' := by
    intro x y z w h k
    rw [show x * z - y * w = (x - y) * z + y * (z - w) by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]]
    exact ρ.scalarRank_add_zero
      (le_antisymm ((ρ.scalarRank_mul_le _ _).1.trans_eq h) (ρ.rank_nonneg _))
      (le_antisymm ((ρ.scalarRank_mul_le _ _).2.trans_eq k) (ρ.rank_nonneg _))

theorem rank_eq_zero_iff (A : Mat R m n) :
    ρ.rank A = 0 ↔ ∀ i j, ρ.scalarRank (A i j) = 0 := by
  constructor
  · intro h i j
    exact le_antisymm ((ρ.rank_submatrix_le A (fun _ : Fin 1 => i)
      (fun _ : Fin 1 => j)).trans_eq h) (ρ.rank_nonneg _)
  intro h
  let L := fun i : Fin m => (of fun (a : Fin m) (_ : Fin 1) => if a = i then (1 : R) else 0)
  let U := fun j : Fin n => (of fun (_ : Fin 1) (b : Fin n) => if b = j then (1 : R) else 0)
  let X := fun i j => (of fun (_ _ : Fin 1) => A i j)
  have he : A = ∑ i, ∑ j, L i * X i j * U j := by
    ext a b
    simp [Matrix.sum_apply, L, U, X, Matrix.mul_apply, ite_mul, mul_ite]
  rw [he]
  refine ρ.rank_sum_eq_zero _ _ fun i _ => ρ.rank_sum_eq_zero _ _ fun j _ => ?_
  exact le_antisymm (((ρ.rank_mul_le_left _ _).trans
    (ρ.rank_mul_le_right (L i) (X i j))).trans_eq (h i j)) (ρ.rank_nonneg _)

theorem rank_eq_of_congruent (A B : Mat R m n) (h : A.map ρ.rankCongruence.mk' =
    B.map ρ.rankCongruence.mk') : ρ.rank A = ρ.rank B := by
  suffices ∀ X Y : Mat R m n, X.map ρ.rankCongruence.mk' = Y.map ρ.rankCongruence.mk' →
      ρ.rank X ≤ ρ.rank Y from le_antisymm (this A B h) (this B A h.symm)
  intro X Y e
  have hz : ρ.rank (X - Y) = 0 := by
    refine (ρ.rank_eq_zero_iff _).mpr fun i j => ?_
    exact (Quotient.exact (s := ρ.rankCongruence.toSetoid)
      (show ρ.rankCongruence.mk' (X i j) = ρ.rankCongruence.mk' (Y i j) from
        congrArg (fun M => M i j) e))
  have hl := ρ.rank_add_le (X - Y) Y
  rwa [sub_add_cancel, hz, zero_add] at hl

def quotientRank : SylvesterRank ρ.rankCongruence.Quotient :=
  (exists_of_surjective ρ.rankCongruence.mk' ρ.rankCongruence.mk'_surjective ρ
    (fun _ _ => ρ.rank_eq_of_congruent)).choose

theorem quotientRank_map (A : Mat R m n) :
    ρ.quotientRank.rank (A.map ρ.rankCongruence.mk') = ρ.rank A :=
  (exists_of_surjective ρ.rankCongruence.mk' ρ.rankCongruence.mk'_surjective ρ
    (fun _ _ => ρ.rank_eq_of_congruent)).choose_spec m n A

theorem quotientRank_faithful (A : Mat ρ.rankCongruence.Quotient m n) :
    ρ.quotientRank.rank A = 0 ↔ A = 0 := by
  obtain ⟨X, rfl⟩ := lift_matrix _ ρ.rankCongruence.mk'_surjective A
  rw [ρ.quotientRank_map, ρ.rank_eq_zero_iff]
  constructor
  · intro h
    ext i j
    change ρ.rankCongruence.mk' (X i j) = 0
    rw [← map_zero ρ.rankCongruence.mk']
    apply Quotient.sound (s := ρ.rankCongruence.toSetoid)
    change ρ.scalarRank (X i j - 0) = 0
    rw [sub_zero, h]
  · intro h
    rw [← ρ.rank_eq_zero_iff, ← ρ.quotientRank_map, h, ρ.quotientRank.rank_zero]

end B0194.SylvesterRank

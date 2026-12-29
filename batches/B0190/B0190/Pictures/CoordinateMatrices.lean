module

public import B0190.Pictures.LinearRelations

@[expose] public section

namespace B0190

noncomputable section

open scoped Classical
open Matrix Statements.Diagram

variable {V J I k : Type*} [Field k] [Fintype V] [DecidableEq V] [Fintype J] [DecidableEq J]
  [Fintype I] {M N D : ℕ} {d : I → Fin (M + 1) → ℕ}
  (e : Configurations d (J → V × Fin N) D ≃ Fin D) (j : J)

def localCoordinates : Fin D ≃ V × (({i // i ≠ j} → V) × complementSpace d J V N D) :=
  (tensorCoordinates e).trans
    ((Equiv.prodCongr (Equiv.funSplitAt j V) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

def coordinateMatrix : GL V k →* GL (Fin D) k := amplification (localCoordinates e j)

theorem tensorMatrix_single (A : GL V k) (x y : J → V) :
    (tensorRepresentation (Pi.mulSingle j A)).val x y =
      if (fun i : {i // i ≠ j} => x i.val) = (fun i : {i // i ≠ j} => y i.val) then
        A.val (x j) (y j) else 0 := by
  rw [tensorRepresentation_apply]
  split
  · rename_i h
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro i _ hi
      have hh : x i = y i := congrFun h ⟨i, hi⟩
      simp [Pi.mulSingle_eq_of_ne hi, hh]
  · rename_i h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i.val)
      (by rw [Pi.mulSingle_eq_of_ne i.property, Units.val_one, Matrix.one_apply, ite_eq_right hi])

theorem coordinateMatrix_eq (A : GL V k) :
    coordinateMatrix e j A = edgeRepresentation e (Pi.mulSingle j A) := by
  apply Units.ext
  ext x y
  let t := tensorCoordinates e
  change (amplification (localCoordinates e j) A).val x y =
    (amplification t (tensorRepresentation (Pi.mulSingle j A))).val x y
  rw [amplification_apply, amplification_apply, tensorMatrix_single]
  have he : (localCoordinates e j x).2 = (localCoordinates e j y).2 ↔
      (fun i : {i // i ≠ j} => (t x).1 i) = (fun i : {i // i ≠ j} => (t y).1 i) ∧
      (t x).2 = (t y).2 := ⟨fun h => Prod.mk.inj h, fun h => Prod.ext h.1 h.2⟩
  split_ifs <;> first | rfl | tauto

theorem coordinateMatrix_distance (A B : GL V k) {δ : ℝ}
    (h : ((B.val - A.val).rank : ℝ) ≤ δ * Fintype.card V) :
    rankDistance (coordinateMatrix e j A) (coordinateMatrix e j B) ≤ δ * D := by
  let W := ({i // i ≠ j} → V) × complementSpace d J V N D
  have he : D = Fintype.card V * Fintype.card W := by
    simpa only [W, Fintype.card_fin, Fintype.card_prod] using
      Fintype.card_congr (localCoordinates e j)
  unfold rankDistance coordinateMatrix
  rw [rank_amplification_sub, Nat.cast_mul]
  have hh : (D : ℝ) = Fintype.card V * (Fintype.card W : ℝ) := by exact_mod_cast he
  rw [hh, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem edgeRepresentation_distance (A B : J → GL V k) {δ : ℝ}
    (h : ∀ i, (((B i).val - (A i).val).rank : ℝ) ≤ δ * Fintype.card V) :
    rankDistance (edgeRepresentation e A) (edgeRepresentation e B) ≤
      Fintype.card J * (δ * D) := by
  let g (S : Finset J) (i : J) := if i ∈ S then B i else A i
  have aux (S : Finset J) :
      rankDistance (edgeRepresentation e A) (edgeRepresentation e (g S)) ≤
        S.card * (δ * D) := by
    induction S using Finset.induction_on with
    | empty => simp [g, rankDistance]
    | @insert i S hi ih =>
      have he : g (insert i S) = g S * (Pi.mulSingle i (A i))⁻¹ * Pi.mulSingle i (B i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [g, hi]
        · simp [g, hj]
      rw [he, map_mul, map_mul, map_inv, Finset.card_insert_of_notMem hi, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      refine (rankDistance_triangle _ _ _).trans (add_le_add ih ?_)
      rw [mul_assoc, ← coordinateMatrix_eq, ← coordinateMatrix_eq]
      have ht := coordinateMatrix_distance e i (A i) (B i) (h i)
      rw [← rankDistance_mul_left (coordinateMatrix e i (A i))⁻¹, inv_mul_cancel] at ht
      have hh := rankDistance_mul_left (edgeRepresentation e (g S)) 1
        ((coordinateMatrix e i (A i))⁻¹ * coordinateMatrix e i (B i))
      rw [mul_one] at hh
      exact hh.le.trans ht
  simpa [g] using aux Finset.univ

end

end B0190

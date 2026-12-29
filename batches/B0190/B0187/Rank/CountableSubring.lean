module

public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

namespace B0187

noncomputable section

open Set

variable {R : Type*} [Ring R]

theorem countable_subring_closure {s : Set R} (h : s.Countable) :
    Countable (Subring.closure s) := by
  let : Countable s := h
  let f : FreeRing s →+* R := FreeRing.lift Subtype.val
  have he : Subring.closure s ≤ f.range := by
    refine Subring.closure_le.mpr fun x hx => ⟨FreeRing.of ⟨x, hx⟩, ?_⟩
    simp [f]
  exact (countable_range f).mono he

theorem exists_matrix_level (B : ℕ → Subring R) (hB : Monotone B) {a b : ℕ}
    (X : Matrix (Fin a) (Fin b) ↥(⨆ i, B i)) :
    ∃ n, ∀ i j, (X i j : R) ∈ B n := by
  choose d hd using fun i j => (Subring.mem_iSup_of_directed hB.directed_le).mp (X i j).property
  refine ⟨Finset.univ.sup fun i => Finset.univ.sup (d i), fun i j => ?_⟩
  apply hB _ (hd i j)
  exact (Finset.le_sup (f := d i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i => Finset.univ.sup (d i)) (Finset.mem_univ i))

def matrixValues (F : ∀ a b c d : ℕ,
    Matrix (Fin a) (Fin b) R → Matrix (Fin c) (Fin d) R → Set R) (S : Subring R) : Set R :=
  ⋃ a, ⋃ b, ⋃ c, ⋃ d, ⋃ (X : Matrix (Fin a) (Fin b) S), ⋃ (Y : Matrix (Fin c) (Fin d) S),
    F a b c d (X.map S.subtype) (Y.map S.subtype)

theorem exists_countable_subring (s : Set R) (hs : s.Countable)
    (F : ∀ a b c d : ℕ, Matrix (Fin a) (Fin b) R → Matrix (Fin c) (Fin d) R → Set R)
    (hF : ∀ a b c d X Y, (F a b c d X Y).Countable) :
    ∃ S : Subring R, Countable S ∧ s ⊆ S ∧ ∀ a b c d
      (X : Matrix (Fin a) (Fin b) S) (Y : Matrix (Fin c) (Fin d) S),
      F a b c d (X.map S.subtype) (Y.map S.subtype) ⊆ S := by
  let step (S : Subring R) := Subring.closure ((S : Set R) ∪ matrixValues F S)
  let B : ℕ → Subring R := Nat.rec (Subring.closure s) (fun _ S => step S)
  have he (n : ℕ) : B (n + 1) = step (B n) := rfl
  have hB : Monotone B := monotone_nat_of_le_succ fun n x hx =>
    Subring.subset_closure (Set.mem_union_left (matrixValues F (B n)) hx)
  have hc (n : ℕ) : Countable ↥(B n) := by
    induction n with
    | zero => exact countable_subring_closure hs
    | succ n ih =>
      let : Countable ↥(B n) := ih
      have hm (a b : ℕ) : Countable (Matrix (Fin a) (Fin b) ↥(B n)) :=
        inferInstanceAs (Countable (Fin a → Fin b → ↥(B n)))
      have hset : Set.Countable (SetLike.coe (B n)) := ih
      rw [he]
      refine countable_subring_closure (hset.union ?_)
      unfold matrixValues
      refine countable_iUnion fun a => countable_iUnion fun b =>
        countable_iUnion fun c => countable_iUnion fun d => ?_
      let : Countable (Matrix (Fin a) (Fin b) ↥(B n)) := hm a b
      let : Countable (Matrix (Fin c) (Fin d) ↥(B n)) := hm c d
      exact countable_iUnion fun _ => countable_iUnion fun _ => hF _ _ _ _ _ _
  refine ⟨⨆ n, B n, ?_, fun x hx => le_iSup B 0 (Subring.subset_closure hx), ?_⟩
  · change ((⨆ i, B i : Subring R) : Set R).Countable
    rw [Subring.coe_iSup_of_directed hB.directed_le]
    exact countable_iUnion fun n => hc n
  intro a b c d X Y x hx
  obtain ⟨m, hm⟩ := exists_matrix_level B hB X
  obtain ⟨n, hn⟩ := exists_matrix_level B hB Y
  let l := max m n
  let P : Matrix (Fin a) (Fin b) ↥(B l) :=
    Matrix.of fun i j => ⟨_, hB (le_max_left m n) (hm i j)⟩
  let Q : Matrix (Fin c) (Fin d) ↥(B l) :=
    Matrix.of fun i j => ⟨_, hB (le_max_right m n) (hn i j)⟩
  apply le_iSup B (l + 1)
  rw [he]
  refine Subring.subset_closure (Set.mem_union_right _ ?_)
  exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨c, mem_iUnion.mpr
    ⟨d, mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨Q, hx⟩⟩⟩⟩⟩⟩

end

end B0187

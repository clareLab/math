module

public import B0027.Pair

@[expose] public section

namespace B0027
open Finset B0023 B0023.Statements B0027.Statements

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X] [DecidableEq X] {k l : ℕ}

private def stack (A : StrongScheme I X k) (B : StrongScheme J X l) :
    StrongScheme (I ⊕ J) X (k+l) where
  keep s := Sum.elim (A.keep (s ∘ Sum.inl)) (B.keep (s ∘ Sum.inr))
  answer s := Sum.elim (A.answer (s ∘ Sum.inl)) (B.answer (s ∘ Sum.inr))
  safe := by
    constructor
    · rintro s h (i|j)
      · exact A.safe.subset _ (fun x => h (.inl x)) i
      exact B.safe.subset _ (fun x => h (.inr x)) j
    · rintro s h (i|j)
      · exact A.safe.correct _ (fun x => h (.inl x)) i
      exact B.safe.correct _ (fun x => h (.inr x)) j
    · intro s t live kept sub
      apply congrArg₂ Sum.elim
      · exact A.safe.stays _ _ (fun x => live (.inl x)) (fun x => kept (.inl x))
          (fun x => sub (.inl x))
      exact B.safe.stays _ _ (fun x => live (.inr x)) (fun x => kept (.inr x))
        (fun x => sub (.inr x))
  bound s h := by
    rw [Fintype.sum_sum_type]
    exact Nat.add_le_add (A.bound _ (fun x => h (.inl x))) (B.bound _ (fun x => h (.inr x)))
  fixed s t live kept sub := congrArg₂ Sum.elim
    (A.fixed _ _ (fun x => live (.inl x)) (fun x => kept (.inl x)) (fun x => sub (.inl x)))
    (B.fixed _ _ (fun x => live (.inr x)) (fun x => kept (.inr x)) (fun x => sub (.inr x)))

private def rows (e : I ≃ J) (C : StrongScheme J X k) : StrongScheme I X k where
  keep s := C.keep (s ∘ e.symm) ∘ e
  answer s := C.answer (s ∘ e.symm) ∘ e
  safe := by
    constructor
    · intro s live i
      simpa using C.safe.subset (s ∘ e.symm) (fun j => live _) (e i)
    · intro s live i
      simpa using C.safe.correct (s ∘ e.symm) (fun j => live _) (e i)
    · intro s t live kept sub
      have eq := C.safe.stays (s ∘ e.symm) (t ∘ e.symm) (fun _ => live _)
        (fun j => by simpa using kept (e.symm j)) (fun _ => sub _)
      exact congrArg (· ∘ e) eq
  bound s h := by
    refine le_trans (Fintype.sum_equiv e _ (fun j => (C.keep (s ∘ e.symm) j).card)
      (fun _ => rfl)).le ?_
    exact C.bound _ (fun j => h _)
  fixed s t live kept sub := by
    have eq := C.fixed (s ∘ e.symm) (t ∘ e.symm) (fun _ => live _)
      (fun j => by simpa using kept (e.symm j)) (fun _ => sub _)
    exact congrArg (· ∘ e) eq

private theorem paired (n : ℕ) [NeZero n] (b : ℕ) :
    Nonempty (StrongScheme (Fin b) (Fin n) ((b*(n-1)+1)/2)) := by
  induction b using Nat.twoStepInduction with
  | zero =>
    exact ⟨⟨⟨fun _ i => i.elim0, fun _ i => i.elim0,
      ⟨fun _ _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ _ _ _ => rfl⟩,
      by simp⟩, fun _ _ _ _ _ => rfl⟩⟩
  | one =>
    obtain ⟨C⟩ := single_strong n
    have size_eq : (1*(n-1)+1)/2 = n/2 := by have := NeZero.ne n; omega
    rw [size_eq]
    exact ⟨rows (Fintype.equivOfCardEq (by simp)) C⟩
  | more b ih _ =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := pair_strong n
    have size_eq : ((b+2)*(n-1)+1)/2 = (b*(n-1)+1)/2 + (n-1) := by
      rw [Nat.add_mul]
      omega
    rw [size_eq]
    exact ⟨rows (Fintype.equivOfCardEq (by simp)) (stack A B)⟩

theorem strong_upper (n b k : ℕ) (pos : 0 < n) (le : b * (n - 1) ≤ 2 * k) :
    Nonempty (StrongScheme (Fin b) (Fin n) k) := by
  have : NeZero n := ⟨pos.ne'⟩
  obtain ⟨C⟩ := paired n b
  exact ⟨C.relax (by omega)⟩

theorem strong_toScheme {I X : Type} [Fintype I] [Fintype X] [DecidableEq X] {k : ℕ}
    (C : StrongScheme I X k) : Nonempty (Scheme I X k) :=
  ⟨C.toScheme⟩

theorem strongSchemeOptimal : StrongSchemeOptimal := by
  intro n b k pos
  have : NeZero n := ⟨pos.ne'⟩
  exact ⟨fun ⟨C⟩ => (optimal n b k).mp (strong_toScheme C), strong_upper n b k pos⟩

end B0027

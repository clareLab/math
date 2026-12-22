module

public import B0027.Pair

@[expose] public section

namespace B0027
open Finset B0023 B0023.Statements B0027.Statements

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X] [DecidableEq X] {k l : ℕ}

private def sumScheme (A : StrongScheme I X k) (B : StrongScheme J X l) :
    StrongScheme (I ⊕ J) X (k+l) where
  keep s := Sum.elim (A.keep (s ∘ Sum.inl)) (B.keep (s ∘ Sum.inr))
  answer s := Sum.elim (A.answer (s ∘ Sum.inl)) (B.answer (s ∘ Sum.inr))
  spec := by
    constructor
    · rintro s h (i|j)
      · exact A.spec.subset _ (fun x => h (.inl x)) i
      exact B.spec.subset _ (fun x => h (.inr x)) j
    · rintro s h (i|j)
      · exact A.spec.correct _ (fun x => h (.inl x)) i
      exact B.spec.correct _ (fun x => h (.inr x)) j
    · intro s t hs kept sub
      apply congrArg₂ Sum.elim
      · exact A.spec.stays _ _ (fun x => hs (.inl x)) (fun x => kept (.inl x))
          (fun x => sub (.inl x))
      exact B.spec.stays _ _ (fun x => hs (.inr x)) (fun x => kept (.inr x))
        (fun x => sub (.inr x))
  bound s h := by
    rw [Fintype.sum_sum_type]
    exact Nat.add_le_add (A.bound _ (fun x => h (.inl x))) (B.bound _ (fun x => h (.inr x)))
  fixed s t hs kept sub := congrArg₂ Sum.elim
    (A.fixed _ _ (fun x => hs (.inl x)) (fun x => kept (.inl x)) (fun x => sub (.inl x)))
    (B.fixed _ _ (fun x => hs (.inr x)) (fun x => kept (.inr x)) (fun x => sub (.inr x)))

private def reindex (e : I ≃ J) (C : StrongScheme J X k) : StrongScheme I X k where
  keep s := C.keep (s ∘ e.symm) ∘ e
  answer s := C.answer (s ∘ e.symm) ∘ e
  spec := by
    constructor
    · intro s hs i
      simpa using C.spec.subset (s ∘ e.symm) (fun j => hs _) (e i)
    · intro s hs i
      simpa using C.spec.correct (s ∘ e.symm) (fun j => hs _) (e i)
    · intro s t hs kept sub
      have eq := C.spec.stays (s ∘ e.symm) (t ∘ e.symm) (fun _ => hs _)
        (fun j => by simpa using kept (e.symm j)) (fun _ => sub _)
      exact congrArg (· ∘ e) eq
  bound s h := by
    refine le_trans (Fintype.sum_equiv e _ (fun j => (C.keep (s ∘ e.symm) j).card)
      (fun _ => rfl)).le ?_
    exact C.bound _ (fun j => h _)
  fixed s t hs kept sub := by
    have eq := C.fixed (s ∘ e.symm) (t ∘ e.symm) (fun _ => hs _)
      (fun j => by simpa using kept (e.symm j)) (fun _ => sub _)
    exact congrArg (· ∘ e) eq

private theorem exists_scheme (n : ℕ) [NeZero n] (b : ℕ) :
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
    exact ⟨reindex (Fintype.equivOfCardEq (by simp)) C⟩
  | more b ih _ =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := pair_strong n
    have size_eq : ((b+2)*(n-1)+1)/2 = (b*(n-1)+1)/2 + (n-1) := by
      rw [Nat.add_mul]
      omega
    rw [size_eq]
    exact ⟨reindex (Fintype.equivOfCardEq (by simp)) (sumScheme A B)⟩

theorem strong_upper (n b k : ℕ) (pos : 0 < n) (le : b * (n - 1) ≤ 2 * k) :
    Nonempty (StrongScheme (Fin b) (Fin n) k) := by
  have : NeZero n := ⟨pos.ne'⟩
  obtain ⟨C⟩ := exists_scheme n b
  exact ⟨C.relax (by omega)⟩

end B0027

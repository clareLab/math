module

public import B0023.Pair

@[expose] public section

namespace B0023
open Finset Statements

variable {I J X : Type} [Fintype I] [Fintype J] {k l : ℕ}

private def sumScheme (A : Scheme I X k) (B : Scheme J X l) : Scheme (I ⊕ J) X (k+l) where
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

private def reindex (e : I ≃ J) (C : Scheme J X k) : Scheme I X k where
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

private theorem exists_scheme (n : ℕ) [NeZero n] (b : ℕ) :
    Nonempty (Scheme (Fin b) (Fin n) ((b*(n-1)+1)/2)) := by
  induction b using Nat.twoStepInduction with
  | zero =>
    exact ⟨⟨fun _ i => i.elim0, fun _ i => i.elim0,
      ⟨fun _ _ i => i.elim0, fun _ _ i => i.elim0, fun _ _ _ _ _ => rfl⟩,
      by simp⟩⟩
  | one =>
    obtain ⟨C⟩ := (single_iff n (n/2)).mpr le_rfl
    have size_eq : (1*(n-1)+1)/2 = n/2 := by have := NeZero.ne n; omega
    rw [size_eq]
    exact ⟨reindex (Fintype.equivOfCardEq (by simp)) C⟩
  | more b ih _ =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := (pair_iff n (n-1)).mpr le_rfl
    have size_eq : ((b+2)*(n-1)+1)/2 = (b*(n-1)+1)/2 + (n-1) := by
      rw [Nat.add_mul]
      omega
    rw [size_eq]
    exact ⟨reindex (Fintype.equivOfCardEq (by simp)) (sumScheme A B)⟩

theorem optimal (n b k : ℕ) [NeZero n] :
    Nonempty (Scheme (Fin b) (Fin n) k) ↔ b*(n-1) ≤ 2*k := by
  constructor
  · rintro ⟨C⟩
    simpa only [Fintype.card_fin] using C.spec.lower C.bound
  · intro le
    obtain ⟨C⟩ := exists_scheme n b
    exact ⟨⟨C.keep, C.answer, C.spec, fun s h => (C.bound s h).trans (by omega)⟩⟩

end B0023

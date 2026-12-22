module

public import B0023.Pair
public import B0023.Transfer
public import B0025.Statements.Main

@[expose] public section

namespace B0025
open Finset B0023 B0023.Statements B0025.Statements

abbrev Ex (M N : ℕ) := (Fin M → Fin N) × Bool

variable {M N : ℕ}

def Thresholds.of (j : Fin M) (t : ℕ) (ht : t ≤ N) : Thresholds M N :=
  (⟨cut j t, j, t, ht, rfl⟩ : {f : (Fin M → Fin N) → Bool // ∃ j t, t ≤ N ∧ f = cut j t})

@[simp] theorem Thresholds.of_val (j : Fin M) (t : ℕ) (ht : t ≤ N) :
    (Thresholds.of j t ht).1 = cut j t := rfl

theorem Thresholds.ext {h h' : Thresholds M N} (e : h.1 = h'.1) : h = h' := Subtype.ext e

theorem fits_of {z : Ex M N} {j : Fin M} {t : ℕ} {ht : t ≤ N} :
    fits z (Thresholds.of j t ht) ↔ cut j t z.1 = z.2 := Iff.rfl

@[simp] theorem cut_zero (j : Fin M) (x : Fin M → Fin N) : cut j 0 x = true := by
  simp [cut]

@[simp] theorem cut_top (j : Fin M) (x : Fin M → Fin N) : cut j N x = false := by
  simp [cut]

theorem cut_true {j : Fin M} {t : ℕ} {x : Fin M → Fin N} : cut j t x = true ↔ t ≤ x j := by
  simp [cut]

theorem cut_false {j : Fin M} {t : ℕ} {x : Fin M → Fin N} :
    cut j t x = false ↔ (x j : ℕ) < t := by
  simp [cut]

theorem Compression.mono {I Z H : Type} [Fintype I] {test : Z → H → Prop} {k l : ℕ}
    (le : k ≤ l) : Nonempty (Compression I test k) → Nonempty (Compression I test l) := by
  rintro ⟨C⟩
  exact ⟨⟨C.keep, C.out, C.subset, C.correct, C.stays, fun s h => (C.bound s h).trans le⟩⟩

theorem Compression.transfer {I Z H H' : Type} [Fintype I] {test : Z → H → Prop} {k : ℕ}
    (g : H' → H) (onto : Function.Surjective g)
    (C : Compression I (fun z h => test z (g h)) k) : Nonempty (Compression I test k) := by
  have lift {s : Sample I Z} (h : ∃ f, Agrees test s f) :
      ∃ f, Agrees (fun z h => test z (g h)) s f := by
    obtain ⟨f, hf⟩ := h
    refine ⟨fun i => Function.surjInv onto (f i), fun i z hz => ?_⟩
    change test z (g (Function.surjInv onto (f i)))
    rw [Function.surjInv_eq onto]
    exact hf i z hz
  refine ⟨⟨C.keep, fun s i => g (C.out s i), fun s h => C.subset s (lift h),
    fun s h => C.correct s (lift h), fun s t h kept sub => ?_, fun s h => C.bound s (lift h)⟩⟩
  rw [C.stays s t (lift h) kept sub]

end B0025

module

public import B0023.Main
public import B0027.Statements.Basic

@[expose] public section

namespace B0027
open Finset B0023.Statements B0027.Statements

private theorem unit_sum (f : Unit → ℕ) : ∑ i, f i = f () := by simp

theorem relax_strong {I Z H : Type} [Fintype I] {test : Z → H → Prop} {p q : ℕ}
    (C : StrongCompression I test p) (le : p ≤ q) : Nonempty (StrongCompression I test q) :=
  ⟨⟨⟨C.keep, C.out, C.subset, C.correct, C.stays, fun s h => (C.bound s h).trans le⟩,
    C.fixed⟩⟩

section Sum

variable {Z₁ Z₂ H₁ H₂ : Type}

def sumTest (t₁ : Z₁ → H₁ → Prop) (t₂ : Z₂ → H₂ → Prop) : Z₁ ⊕ Z₂ → H₁ × H₂ → Prop
  | .inl z, h => t₁ z h.1
  | .inr z, h => t₂ z h.2

theorem sum_strong {t₁ : Z₁ → H₁ → Prop} {t₂ : Z₂ → H₂ → Prop} {k₁ k₂ : ℕ}
    (A : StrongCompression Unit t₁ k₁) (B : StrongCompression Unit t₂ k₂) :
    Nonempty (StrongCompression Unit (sumTest t₁ t₂) (k₁ + k₂)) := by
  let left (s : Sample Unit (Z₁ ⊕ Z₂)) : Sample Unit Z₁ := fun _ => (s ()).toLeft
  let right (s : Sample Unit (Z₁ ⊕ Z₂)) : Sample Unit Z₂ := fun _ => (s ()).toRight
  have realizable {s : Sample Unit (Z₁ ⊕ Z₂)} (h : ∃ a, Agrees (sumTest t₁ t₂) s a) :
      (∃ a, Agrees t₁ (left s) a) ∧ ∃ a, Agrees t₂ (right s) a := by
    obtain ⟨a, ha⟩ := h
    exact ⟨⟨fun u => (a u).1, fun u z hz => ha u (.inl z) (mem_toLeft.mp hz)⟩,
      ⟨fun u => (a u).2, fun u z hz => ha u (.inr z) (mem_toRight.mp hz)⟩⟩
  have link (s t : Sample Unit (Z₁ ⊕ Z₂))
      (kept : ∀ i, (A.keep (left s) ()).disjSum (B.keep (right s) ()) ⊆ t i)
      (sub : ∀ i, t i ⊆ s i) :
      (∀ i, A.keep (left s) i ⊆ left t i) ∧ (∀ i, left t i ⊆ left s i) ∧
        (∀ i, B.keep (right s) i ⊆ right t i) ∧ (∀ i, right t i ⊆ right s i) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨⟩ x hx
    · exact mem_toLeft.mpr (kept () (inl_mem_disjSum.mpr hx))
    · exact mem_toLeft.mpr (sub () (mem_toLeft.mp hx))
    · exact mem_toRight.mpr (kept () (inr_mem_disjSum.mpr hx))
    · exact mem_toRight.mpr (sub () (mem_toRight.mp hx))
  refine ⟨⟨⟨fun s _ => (A.keep (left s) ()).disjSum (B.keep (right s) ()),
    fun s _ => (A.out (left s) (), B.out (right s) ()), ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rintro s h ⟨⟩ (x | x) hx
    · exact mem_toLeft.mp (A.subset _ (realizable h).1 () (inl_mem_disjSum.mp hx))
    · exact mem_toRight.mp (B.subset _ (realizable h).2 () (inr_mem_disjSum.mp hx))
  · rintro s h ⟨⟩ (z | z) hz
    · exact A.correct _ (realizable h).1 () z (mem_toLeft.mpr hz)
    · exact B.correct _ (realizable h).2 () z (mem_toRight.mpr hz)
  · intro s t h kept sub
    obtain ⟨l₁, l₂, r₁, r₂⟩ := link s t kept sub
    rw [A.stays _ _ (realizable h).1 l₁ l₂, B.stays _ _ (realizable h).2 r₁ r₂]
  · intro s h
    rw [unit_sum, card_disjSum]
    have a := A.bound _ (realizable h).1
    have b := B.bound _ (realizable h).2
    rw [unit_sum] at a b
    omega
  · intro s t h kept sub
    obtain ⟨l₁, l₂, r₁, r₂⟩ := link s t kept sub
    show (fun _ => (A.keep (left t) ()).disjSum (B.keep (right t) ())) =
      fun _ => (A.keep (left s) ()).disjSum (B.keep (right s) ())
    rw [A.fixed _ _ (realizable h).1 l₁ l₂, B.fixed _ _ (realizable h).2 r₁ r₂]

end Sum

section Flat

variable {I Z H : Type} [Fintype I] [DecidableEq I] [DecidableEq Z]

def flatTest (test : Z → H → Prop) : I × Z → (I → H) → Prop := fun z h => test z.2 (h z.1)

theorem flat_strong {test : Z → H → Prop} {k : ℕ} (C : StrongCompression I test k) :
    Nonempty (StrongCompression Unit (flatTest (I := I) test) k) := by
  let split (s : Sample Unit (I × Z)) : Sample I Z :=
    fun i => ((s ()).filter fun p => p.1 = i).image Prod.snd
  let join (r : Sample I Z) : Sample Unit (I × Z) :=
    fun _ => univ.biUnion fun i => (r i).image (Prod.mk i)
  have mem_split (s : Sample Unit (I × Z)) (i : I) (z : Z) : z ∈ split s i ↔ (i, z) ∈ s () := by
    simp [split]
  have mem_join (r : Sample I Z) (i : I) (z : Z) : (i, z) ∈ join r () ↔ z ∈ r i := by
    simp [join]
  have realizable {s : Sample Unit (I × Z)} (h : ∃ a, Agrees (flatTest test) s a) :
      ∃ a, Agrees test (split s) a := by
    obtain ⟨a, ha⟩ := h
    exact ⟨a (), fun i z hz => ha () (i, z) ((mem_split s i z).mp hz)⟩
  have link (s t : Sample Unit (I × Z)) (kept : ∀ u, join (C.keep (split s)) () ⊆ t u)
      (sub : ∀ u, t u ⊆ s u) :
      (∀ i, C.keep (split s) i ⊆ split t i) ∧ (∀ i, split t i ⊆ split s i) := by
    refine ⟨fun i z hz => ?_, fun i z hz => ?_⟩
    · exact (mem_split t i z).mpr (kept () ((mem_join _ i z).mpr hz))
    · exact (mem_split s i z).mpr (sub () ((mem_split t i z).mp hz))
  refine ⟨⟨⟨fun s => join (C.keep (split s)), fun s _ => C.out (split s), ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rintro s h ⟨⟩ ⟨i, z⟩ hz
    exact (mem_split s i z).mp (C.subset _ (realizable h) i ((mem_join _ i z).mp hz))
  · rintro s h ⟨⟩ ⟨i, z⟩ hz
    exact C.correct _ (realizable h) i z ((mem_split s i z).mpr hz)
  · intro s t h kept sub
    obtain ⟨l₁, l₂⟩ := link s t kept sub
    rw [C.stays _ _ (realizable h) l₁ l₂]
  · intro s h
    rw [unit_sum]
    refine (card_biUnion_le).trans ((sum_le_sum fun i _ => card_image_le).trans ?_)
    exact C.bound _ (realizable h)
  · intro s t h kept sub
    obtain ⟨l₁, l₂⟩ := link s t kept sub
    show join (C.keep (split t)) = join (C.keep (split s))
    rw [C.fixed _ _ (realizable h) l₁ l₂]

end Flat

theorem reindex_strong {Z Z' H H' : Type} {test : Z → H → Prop} {test' : Z' → H' → Prop}
    {k : ℕ} (e : Z' ≃ Z) (f : H' ≃ H) (same : ∀ z h, test' z h ↔ test (e z) (f h))
    (C : StrongCompression Unit test k) : Nonempty (StrongCompression Unit test' k) := by
  let there (s : Sample Unit Z') : Sample Unit Z := fun _ => (s ()).map e.toEmbedding
  let back (r : Sample Unit Z) : Sample Unit Z' := fun _ => (r ()).map e.symm.toEmbedding
  have mem_there (s : Sample Unit Z') (z : Z) : z ∈ there s () ↔ e.symm z ∈ s () := by
    simp [there]
  have mem_back (r : Sample Unit Z) (z : Z') : z ∈ back r () ↔ e z ∈ r () := by
    simp [back]
  have realizable {s : Sample Unit Z'} (h : ∃ a, Agrees test' s a) :
      ∃ a, Agrees test (there s) a := by
    obtain ⟨a, ha⟩ := h
    refine ⟨fun u => f (a u), ?_⟩
    rintro ⟨⟩ z hz
    have := (same _ _).mp (ha () _ ((mem_there s z).mp hz))
    rwa [e.apply_symm_apply] at this
  have link (s t : Sample Unit Z') (kept : ∀ u, back (C.keep (there s)) () ⊆ t u)
      (sub : ∀ u, t u ⊆ s u) :
      (∀ i, C.keep (there s) i ⊆ there t i) ∧ (∀ i, there t i ⊆ there s i) := by
    refine ⟨?_, ?_⟩ <;> rintro ⟨⟩ z hz
    · refine (mem_there t z).mpr (kept () ((mem_back _ _).mpr ?_))
      rwa [e.apply_symm_apply]
    · exact (mem_there s z).mpr (sub () ((mem_there t z).mp hz))
  refine ⟨⟨⟨fun s => back (C.keep (there s)), fun s _ => f.symm (C.out (there s) ()),
    ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · rintro s h ⟨⟩ z hz
    have := (mem_there s _).mp (C.subset _ (realizable h) () ((mem_back _ z).mp hz))
    rwa [e.symm_apply_apply] at this
  · rintro s h ⟨⟩ z hz
    refine (same _ _).mpr ?_
    rw [f.apply_symm_apply]
    exact C.correct _ (realizable h) () (e z) ((mem_there s _).mpr (by rwa [e.symm_apply_apply]))
  · intro s t h kept sub
    obtain ⟨l₁, l₂⟩ := link s t kept sub
    rw [C.stays _ _ (realizable h) l₁ l₂]
  · intro s h
    rw [unit_sum]
    have := C.bound _ (realizable h)
    rw [unit_sum] at this
    simpa [back] using this
  · intro s t h kept sub
    obtain ⟨l₁, l₂⟩ := link s t kept sub
    show back (C.keep (there t)) = back (C.keep (there s))
    rw [C.fixed _ _ (realizable h) l₁ l₂]

end B0027

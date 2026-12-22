module

public import B0027.OddCycle

@[expose] public section

namespace B0027
open Finset B0023 B0023.Statements B0027.Statements

variable {I A X : Type} [Fintype I] [Fintype A] [Fintype X]
    [DecidableEq A] [DecidableEq X] {p q : ℕ}

def StrongScheme.relax (C : StrongScheme I X p) (le : p ≤ q) : StrongScheme I X q :=
  ⟨⟨C.keep, C.answer, C.spec, fun s h => (C.bound s h).trans le⟩, C.fixed⟩

private def closed (s : Sample I (A × X)) : Sample I A :=
  fun i => univ.filter fun a => ∀ x, (a, x) ∈ s i

omit [Fintype I] in
@[simp] private theorem closed_iff {s : Sample I (A × X)} {i : I} {a : A} :
    a ∈ closed s i ↔ ∀ x, (a, x) ∈ s i := by simp [closed]

omit [Fintype I] in
private theorem possible_closed {s : Sample I (A × X)} (h : Possible s) : Possible (closed s) := by
  intro i
  obtain ⟨⟨a, x⟩, miss⟩ := h i
  exact ⟨a, fun e => miss (closed_iff.mp e x)⟩

private def inside (s : Sample I (A × X)) (a : I → A) : Sample I X :=
  fun i => univ.filter fun x => (a i, x) ∈ s i

omit [Fintype I] [Fintype A] in
@[simp] private theorem inside_iff {s : Sample I (A × X)} {i : I} {a : I → A} {x : X} :
    x ∈ inside s a i ↔ (a i, x) ∈ s i := by simp [inside]

theorem compose_strong (C : StrongScheme I A p) (D : StrongScheme I X q) :
    Nonempty (StrongScheme I (A × X) (p * Fintype.card X + q)) := by
  let pick (s : Sample I (A × X)) := C.answer (closed s)
  let part (s : Sample I (A × X)) := inside s (pick s)
  let keepSet (s : Sample I (A × X)) (i : I) := C.keep (closed s) i ×ˢ (univ : Finset X) ∪
    (D.keep (part s) i).image (Prod.mk (pick s i))
  have small (s : Sample I (A × X)) (h : Possible s) : Possible (part s) := by
    intro i
    have can : pick s i ∉ closed s i := C.spec.correct _ (possible_closed h) i
    simpa [part, inside, closed] using can
  have both (s t : Sample I (A × X)) (hs : Possible s) (kept : ∀ i, keepSet s i ⊆ t i)
      (sub : ∀ i, t i ⊆ s i) :
      pick s = pick t ∧ C.keep (closed t) = C.keep (closed s) ∧
        D.answer (part s) = D.answer (part t) ∧ D.keep (part t) = D.keep (part s) := by
    have k1 : ∀ i, C.keep (closed s) i ⊆ closed t i := fun i a ha =>
      closed_iff.mpr fun x => kept i (mem_union_left _ (mem_product.mpr ⟨ha, mem_univ x⟩))
    have k2 : ∀ i, closed t i ⊆ closed s i := fun i _ e =>
      closed_iff.mpr fun x => sub i (closed_iff.mp e x)
    have eq : pick s = pick t := C.spec.stays _ _ (possible_closed hs) k1 k2
    have pt : part t = inside t (pick s) := by
      show inside t (pick t) = inside t (pick s)
      rw [eq]
    have l1 : ∀ i, D.keep (part s) i ⊆ part t i := by
      intro i x hx
      rw [pt]
      exact inside_iff.mpr (kept i (mem_union_right _ (mem_image_of_mem _ hx)))
    have l2 : ∀ i, part t i ⊆ part s i := by
      intro i x hx
      rw [pt] at hx
      exact inside_iff.mpr (sub i (inside_iff.mp hx))
    exact ⟨eq, C.fixed _ _ (possible_closed hs) k1 k2, D.spec.stays _ _ (small _ hs) l1 l2,
      D.fixed _ _ (small _ hs) l1 l2⟩
  refine ⟨⟨⟨keepSet, fun s i => (pick s i, D.answer (part s) i), ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro s h i z hz
    rcases mem_union.mp hz with outer | inner
    · exact closed_iff.mp (C.spec.subset _ (possible_closed h) i (mem_product.mp outer).1) z.2
    obtain ⟨x, hx, rfl⟩ := mem_image.mp inner
    exact inside_iff.mp (D.spec.subset _ (small _ h) i hx)
  · intro s h i hit
    exact D.spec.correct _ (small _ h) i (inside_iff.mpr hit)
  · intro s t hs kept sub
    obtain ⟨eq, -, inner, -⟩ := both s t hs kept sub
    funext i
    exact Prod.ext (congrFun eq i) (congrFun inner i)
  · intro s h
    calc
      _ ≤ ∑ i, ((C.keep (closed s) i).card * Fintype.card X + (D.keep (part s) i).card) := by
        apply sum_le_sum
        intro i _
        refine (card_union_le _ _).trans (Nat.add_le_add ?_ card_image_le)
        rw [card_product, card_univ]
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ (C.bound _ (possible_closed h)))
          (D.bound _ (small _ h))
  · intro s t hs kept sub
    obtain ⟨eq, ck, -, dk⟩ := both s t hs kept sub
    funext i
    show C.keep (closed t) i ×ˢ (univ : Finset X) ∪ (D.keep (part t) i).image (Prod.mk (pick t i))
      = C.keep (closed s) i ×ˢ (univ : Finset X) ∪ (D.keep (part s) i).image (Prod.mk (pick s i))
    rw [ck, dk, ← eq]

theorem restrict_strong [Nonempty X] (e : X ↪ A) (C : StrongScheme I A p) :
    Nonempty (StrongScheme I X p) := by
  classical
  let lift (s : Sample I X) : Sample I A :=
    fun i => univ.filter fun a => ∀ x, e x = a → x ∈ s i
  have mem (s : Sample I X) (i : I) (x : X) : e x ∈ lift s i ↔ x ∈ s i := by
    simp [lift, e.injective.eq_iff]
  have ok {s : Sample I X} (h : Possible s) : Possible (lift s) := by
    intro i
    obtain ⟨x, hx⟩ := h i
    exact ⟨e x, mt (mem _ _ _).mp hx⟩
  let keepSet (s : Sample I X) (i : I) := univ.filter fun x => e x ∈ C.keep (lift s) i
  have both (s t : Sample I X) (hs : Possible s) (kept : ∀ i, keepSet s i ⊆ t i)
      (sub : ∀ i, t i ⊆ s i) :
      C.answer (lift s) = C.answer (lift t) ∧ C.keep (lift t) = C.keep (lift s) := by
    have k1 : ∀ i, C.keep (lift s) i ⊆ lift t i := by
      intro i a ha
      refine mem_filter.mpr ⟨mem_univ _, fun x hx => ?_⟩
      exact kept i (mem_filter.mpr ⟨mem_univ _, hx.symm ▸ ha⟩)
    have k2 : ∀ i, lift t i ⊆ lift s i := fun i a h =>
      mem_filter.mpr ⟨mem_univ _, fun x e' => sub i ((mem_filter.mp h).2 x e')⟩
    exact ⟨C.spec.stays _ _ (ok hs) k1 k2, C.fixed _ _ (ok hs) k1 k2⟩
  refine ⟨⟨⟨keepSet, fun s i => Function.invFun e (C.answer (lift s) i), ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact fun s h i x hx => (mem s i x).mp (C.spec.subset _ (ok h) i (mem_filter.mp hx).2)
  · intro s h i
    have good := C.spec.correct _ (ok h) i
    have hit : ∃ x, e x = C.answer (lift s) i ∧ x ∉ s i := by
      simpa [lift] using good
    obtain ⟨x, hx, no⟩ := hit
    rw [← hx, Function.leftInverse_invFun e.injective x]
    exact no
  · intro s t hs kept sub
    rw [(both s t hs kept sub).1]
  · intro s h
    refine le_trans ?_ (C.bound _ (ok h))
    apply sum_le_sum
    intro i _
    rw [← card_image_of_injective (keepSet s i) e.injective]
    exact card_le_card (image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2)
  · intro s t hs kept sub
    funext i
    show univ.filter (fun x => e x ∈ C.keep (lift t) i) =
      univ.filter (fun x => e x ∈ C.keep (lift s) i)
    rw [(both s t hs kept sub).2]

end B0027

module

public import B0005.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0005

open Statements
open Finset

variable {ι : Type} [Fintype ι] {F : ι → Finset Term} {r : Nat}

theorem Minimal.exists_hitting_set (h : Minimal F) (width : ∀ i, ∀ t ∈ F i, t.card ≤ r)
    (i : ι) (p : Term) :
    ∃ A : Finset Literal, A.card ≤ (Fintype.card ι - 1) * r ∧
      ∀ t ∈ F i, p ⊂ t → ∃ l ∈ A, l ∈ t ∧ l ∉ p := by
  classical
  by_cases exists_t : ∃ t ∈ F i, p ⊂ t
  · obtain ⟨t, ht, sub⟩ := exists_t
    obtain ⟨l, hl, fresh⟩ := exists_of_ssubset sub
    obtain ⟨a, weak, other⟩ := h.erase_satisfiable i t ht l hl
    have old : Fits a p := by
      intro q hq
      exact weak q (mem_erase.mpr ⟨fun e => fresh (e ▸ hq), sub.1 hq⟩)
    let pick (j : ι) := if hj : j ≠ i then (other j hj).choose else (∅ : Term)
    have chosen (j : ι) (hj : j ≠ i) : pick j ∈ F j ∧ Fits a (pick j) := by
      simpa only [pick, dite_eq_left hj] using (other j hj).choose_spec
    let used := (univ.erase i).biUnion pick
    refine ⟨used.image opposite, card_image_le.trans ?_, ?_⟩
    · have bound := card_biUnion_le_card_mul (univ.erase i) pick r (fun j hj =>
        width j _ (chosen j (mem_erase.mp hj).1).1)
      simpa only [card_erase_of_mem (mem_univ i), card_univ] using bound
    · intro u hu pu
      obtain ⟨b, local_ok⟩ := h.consistent i u hu
      by_contra miss
      let x : Assignment := fun v => if v ∈ u.image Prod.fst then b v else a v
      apply h.unsat
      refine ⟨x, fun j => ?_⟩
      by_cases ji : j = i
      · subst j
        exact ⟨u, hu, fun q hq => by
          simp only [x, mem_image_of_mem Prod.fst hq, ↓reduceIte, local_ok q hq]⟩
      · obtain ⟨mem, yes⟩ := chosen j ji
        refine ⟨pick j, mem, fun q hq => ?_⟩
        unfold x
        split
        · rename_i changed
          obtain ⟨v, hv, eq⟩ := mem_image.mp changed
          rw [← eq, local_ok v hv]
          by_contra different
          have flip : opposite q = v := Prod.ext eq.symm (Bool.eq_not_of_ne different).symm
          have in_use : q ∈ used := mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨ji, mem_univ j⟩, hq⟩
          apply miss
          exact ⟨v, mem_image.mpr ⟨q, in_use, flip⟩, hv,
            fun hp => different ((old v hp).symm.trans ((congrArg a eq).trans (yes q hq)))⟩
        · exact yes q hq
  · exact ⟨∅, Nat.zero_le _, fun t ht sub => (exists_t ⟨t, ht, sub⟩).elim⟩

end B0005

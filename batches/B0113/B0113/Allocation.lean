module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace B0113

open Finset

theorem exists_allocation {T α : Type} [DecidableEq T] [DecidableEq α] (X : Finset T)
    (v : T → ℕ) (clean : T → Finset α) (b : T → α → Bool)
    (hall : ∀ F ⊆ X, ∑ x ∈ F, v x ≤ (F.biUnion clean).card) :
    ∃ (P : Finset α) (val : α → Bool), P.card ≤ ∑ x ∈ X, v x ∧
      (∀ x ∈ X, v x ≤ ((P ∩ clean x).filter fun s => val s ≠ b x s).card) ∧
      (∀ s ∈ P, ∃ y ∈ X, s ∈ clean y ∧ val s ≠ b y s) := by
  classical
  set Idx : Finset (Σ _ : T, ℕ) := X.sigma fun x => range (v x) with hIdx
  let tt : Idx → Finset α := fun i => clean i.1.1
  have hH : ∀ s : Finset Idx, s.card ≤ (s.biUnion tt).card := by
    intro s
    set F := s.image fun i => i.1.1 with hF
    have hFX : F ⊆ X := by
      intro x hx
      rw [hF, mem_image] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact (mem_sigma.mp i.2).1
    have h1 : s.card ≤ ∑ x ∈ F, v x := by
      rw [card_eq_sum_card_image (fun i : Idx => i.1.1) s]
      refine sum_le_sum fun x _ => ?_
      calc (s.filter fun i => i.1.1 = x).card ≤ (range (v x)).card := by
            refine card_le_card_of_injOn (fun i => i.1.2) ?_ ?_
            · intro i hi
              rw [mem_coe, mem_filter] at hi
              have h2 := (mem_sigma.mp i.2).2
              rw [hi.2] at h2
              exact h2
            · intro i hi i' hi' he
              rw [mem_coe, mem_filter] at hi hi'
              exact Subtype.ext (Sigma.ext (hi.2.trans hi'.2.symm) (heq_of_eq he))
        _ = v x := card_range _
    have h2 : s.biUnion tt = F.biUnion clean := by
      ext a
      rw [mem_biUnion, mem_biUnion]
      constructor
      · rintro ⟨i, hi, ha⟩
        exact ⟨i.1.1, mem_image_of_mem _ hi, ha⟩
      · rintro ⟨x, hx, ha⟩
        rw [hF, mem_image] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        exact ⟨i, hi, ha⟩
    rw [h2]
    exact h1.trans (hall F hFX)
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tt).mp hH
  let val : α → Bool := fun s =>
    if hs : ∃ i, f i = s then !b (Classical.choose hs).1.1 s else false
  have hval : ∀ i, val (f i) = !b i.1.1 (f i) := by
    intro i
    have hs : ∃ i', f i' = f i := ⟨i, rfl⟩
    show (if hs : ∃ i', f i' = f i then !b (Classical.choose hs).1.1 (f i) else false) = _
    rw [dite_eq_left hs, hfinj (Classical.choose_spec hs)]
  refine ⟨univ.image f, val, ?_, ?_, ?_⟩
  · calc (univ.image f).card ≤ (univ : Finset Idx).card := card_image_le
      _ = Idx.card := by rw [card_univ, Fintype.card_coe]
      _ = ∑ x ∈ X, v x := by
          rw [hIdx, card_sigma]
          exact sum_congr rfl fun x _ => card_range _
  · intro x hx
    let g : range (v x) → α := fun j => f ⟨⟨x, j.1⟩, mem_sigma.mpr ⟨hx, j.2⟩⟩
    have hg : Function.Injective g := by
      intro j j' he
      have := hfinj he
      simp only [Subtype.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at this
      exact Subtype.ext this
    calc v x = (range (v x)).attach.card := by rw [card_attach, card_range]
      _ = ((range (v x)).attach.image g).card := (card_image_of_injective _ hg).symm
      _ ≤ _ := by
          refine card_le_card fun s hs => ?_
          rw [mem_image] at hs
          obtain ⟨j, _, rfl⟩ := hs
          rw [mem_filter, mem_inter]
          refine ⟨⟨mem_image_of_mem _ (mem_univ _), hf _⟩, ?_⟩
          show val (f _) ≠ _
          rw [hval]
          simp
          rfl
  · intro s hs
    rw [mem_image] at hs
    obtain ⟨i, _, rfl⟩ := hs
    refine ⟨i.1.1, (mem_sigma.mp i.2).1, hf i, ?_⟩
    rw [hval]
    simp

end B0113

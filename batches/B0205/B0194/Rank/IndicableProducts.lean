module

public import B0194.Lemmas
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

@[expose] public noncomputable section

namespace B0194

open Multiplicative
open scoped Classical

variable {G : Type*} [Group G]

theorem LocallyIndicable.exists_height (h : LocallyIndicable G)
    (S : Finset G) (hne : ∃ g ∈ S, g ≠ 1) :
    ∃ f : G → ℤ, f 1 = 0 ∧ (∃ g ∈ S, f g ≠ 0) ∧
      ∀ a ∈ S, ∀ b ∈ S, f (a * b) = f a + f b := by
  let H := Subgroup.closure (S : Set G)
  have hs : ∀ a ∈ S, a ∈ H := fun _ ha => Subgroup.subset_closure ha
  have hn : H ≠ ⊥ := by
    obtain ⟨g, hg, hg'⟩ := hne
    exact fun he => hg' (show g ∈ (⊥ : Subgroup G) from he ▸ hs g hg)
  obtain ⟨χ, hχ⟩ := h H hn ((Subgroup.fg_iff _).mpr ⟨S, rfl, S.finite_toSet⟩)
  let f (g : G) := if hg : g ∈ H then (χ ⟨g, hg⟩).toAdd else 0
  have hf (x : H) : f x = (χ x).toAdd := dite_eq_left x.2
  refine ⟨f, (hf 1).trans (by simp), ?_, ?_⟩
  · by_contra! hz
    have hl : H ≤ χ.ker.map H.subtype := by
      unfold H
      rw [Subgroup.closure_le]
      intro g hg
      let x : H := ⟨g, hs g hg⟩
      refine ⟨x, ?_, rfl⟩
      exact toAdd.injective ((hf x).symm.trans (hz g hg))
    obtain ⟨x, hx⟩ := hχ (ofAdd 1)
    obtain ⟨y, hy, he⟩ := hl x.2
    have he' : y = x := Subtype.ext he
    have hu : χ x = 1 := he' ▸ (show χ y = 1 from hy)
    rw [hx] at hu
    exact one_ne_zero (show (1 : ℤ) = 0 from congrArg toAdd hu)
  · intro a ha b hb
    let x : H := ⟨a, hs _ ha⟩
    let y : H := ⟨b, hs _ hb⟩
    change f ↑(x * y) = f x + f y
    rw [hf, hf, hf, map_mul, toAdd_mul]

theorem LocallyIndicable.uniqueProds (h : LocallyIndicable G) : UniqueProds G := by
  suffices ∀ (n : ℕ) (A B : Finset G), A.card + B.card ≤ n → A.Nonempty → B.Nonempty →
      ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b from
    ⟨fun {A B} => this _ A B le_rfl⟩
  intro n
  induction n with
  | zero =>
    intro A B he ha _
    have := ha.card_pos
    omega
  | succ n ih =>
    intro A B he ha hb
    obtain ⟨a, ha'⟩ := ha
    obtain ⟨b, hb'⟩ := hb
    let l (x : G) := a⁻¹ * x
    let r (x : G) := x * b⁻¹
    let S := A.image l ∪ B.image r
    have hl (x) (hx : x ∈ A) : l x ∈ S := Finset.mem_union_left _ (Finset.mem_image_of_mem l hx)
    have hr (y) (hy : y ∈ B) : r y ∈ S := Finset.mem_union_right _ (Finset.mem_image_of_mem r hy)
    by_cases hn : ∃ g ∈ S, g ≠ 1
    · obtain ⟨f, hf, hn', hm⟩ := h.exists_height S hn
      obtain ⟨u, hu, hU⟩ := A.exists_max_image (fun x => f (l x)) ⟨a, ha'⟩
      obtain ⟨v, hv, hV⟩ := B.exists_max_image (fun x => f (r x)) ⟨b, hb'⟩
      let C := A.filter fun x => f (l x) = f (l u)
      let D := B.filter fun y => f (r y) = f (r v)
      have hc : C ⊆ A := Finset.filter_subset _ _
      have hd : D ⊆ B := Finset.filter_subset _ _
      have hlt : C.card + D.card ≤ n := by
        have h1 := Finset.card_le_card hc
        have h2 := Finset.card_le_card hd
        by_contra! hgt
        have hca := Finset.eq_of_subset_of_card_le hc (by omega)
        have hdb := Finset.eq_of_subset_of_card_le hd (by omega)
        have hcl (x) (hx : x ∈ A) : f (l x) = f (l u) :=
          (Finset.mem_filter.mp (show x ∈ C by rwa [hca])).2
        have hdr (y) (hy : y ∈ B) : f (r y) = f (r v) :=
          (Finset.mem_filter.mp (show y ∈ D by rwa [hdb])).2
        obtain ⟨g, hg, hne⟩ := hn'
        apply hne
        rcases Finset.mem_union.mp hg with hg | hg
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hg
          rw [hcl x hx, ← hcl a ha', show l a = 1 from inv_mul_cancel a, hf]
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hg
          rw [hdr y hy, ← hdr b hb', show r b = 1 from mul_inv_cancel b, hf]
      obtain ⟨x, hx, y, hy, hxy⟩ := ih C D hlt
        ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩ ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      refine ⟨x, hc hx, y, hd hy, ?_⟩
      intro p q hp hq heq
      have hh : l p * r q = l x * r y := by
        unfold l r
        rw [← mul_assoc, mul_assoc a⁻¹ p q, heq, ← mul_assoc a⁻¹ x y, mul_assoc]
      have ht := congrArg f hh
      rw [hm _ (hl _ hp) _ (hr _ hq), hm _ (hl _ (hc hx)) _ (hr _ (hd hy)),
        (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at ht
      have h1 : f (l p) ≤ f (l u) := hU _ hp
      have h2 : f (r q) ≤ f (r v) := hV _ hq
      exact hxy (Finset.mem_filter.mpr ⟨hp, by omega⟩) (Finset.mem_filter.mpr ⟨hq, by omega⟩) heq
    · push Not at hn
      refine ⟨a, ha', b, hb', ?_⟩
      intro p q hp hq _
      exact ⟨(inv_mul_eq_one.mp (hn _ (hl p hp))).symm, mul_inv_eq_one.mp (hn _ (hr q hq))⟩

end B0194

module

public import B0192.LocallyIndicable.SubmonoidCharacter
public import Mathlib.Data.Finset.Card

public section

namespace B0192

variable {P : Type*} [Group P]

theorem exists_coset_order (C : Submonoid P) (E : Finset P)
    (hc : ∀ x ∈ E, ∀ y ∈ E, x * y⁻¹ ∈ C ∨ (x * y⁻¹)⁻¹ ∈ C) :
    ∃ d : P → ℕ, ∀ x ∈ E, ∀ y ∈ E,
      (d x ≤ d y ↔ y * x⁻¹ ∈ C) ∧ (d x = d y ↔ x * y⁻¹ ∈ invertibleElements C) := by
  classical
  let L (x : P) := E.filter fun y => x * y⁻¹ ∈ C
  let d (x : P) := (L x).card
  have hm (x y : P) (h : y * x⁻¹ ∈ C) : L x ⊆ L y := by
    intro z hz
    obtain ⟨he, hh⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨he, ?_⟩
    have := C.mul_mem h hh
    rwa [mul_assoc, inv_mul_cancel_left] at this
  have hl (x) (hx : x ∈ E) (y) (hy : y ∈ E) : d x ≤ d y ↔ y * x⁻¹ ∈ C := by
    refine ⟨fun h => ?_, fun h => Finset.card_le_card (hm x y h)⟩
    by_contra hn
    have hi := hc y hy x hx
    rw [mul_inv_rev, inv_inv] at hi
    have he : L y = L x := Finset.eq_of_subset_of_card_le (hm y x (hi.resolve_left hn)) h
    have hh : x ∈ L y := by
      rw [he]
      exact Finset.mem_filter.mpr ⟨hx, by rw [mul_inv_cancel]; exact C.one_mem⟩
    exact hn (Finset.mem_filter.mp hh).2
  refine ⟨d, fun x hx y hy => ⟨hl x hx y hy, ?_⟩⟩
  change d x = d y ↔ x * y⁻¹ ∈ C ∧ (x * y⁻¹)⁻¹ ∈ C
  rw [le_antisymm_iff, hl x hx y hy, hl y hy x hx, mul_inv_rev, inv_inv, and_comm]

theorem exists_ordered_translates (A S : Finset P) :
    ∃ Y : Finset P, ∀ C : Submonoid P, (∀ y ∈ Y, y ∈ C ∨ y⁻¹ ∈ C) →
      ∃ d : P → ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ S, ∀ y ∈ S,
        (d (a * x) = d (b * y) ↔ a * x * (b * y)⁻¹ ∈ invertibleElements C) ∧
        (d (a * x) < d (b * x) ↔ d (a * y) < d (b * y)) := by
  classical
  let E := (A ×ˢ S).image fun t => t.1 * t.2
  let Y := (E ×ˢ E).image fun t => t.1 * t.2⁻¹
  have he (a) (ha : a ∈ A) (s) (hs : s ∈ S) : a * s ∈ E :=
    Finset.mem_image.mpr ⟨(a, s), Finset.mem_product.mpr ⟨ha, hs⟩, rfl⟩
  refine ⟨Y, fun C hc => ?_⟩
  obtain ⟨d, hd⟩ := exists_coset_order C E (fun x hx y hy => hc _
    (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩))
  refine ⟨d, fun a ha b hb x hx y hy => ⟨(hd _ (he a ha x hx) _ (he b hb y hy)).2, ?_⟩⟩
  rw [← not_le, ← not_le, (hd _ (he b hb x hx) _ (he a ha x hx)).1,
    (hd _ (he b hb y hy) _ (he a ha y hy)).1, mul_inv_rev, mul_inv_rev, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_right]

end B0192

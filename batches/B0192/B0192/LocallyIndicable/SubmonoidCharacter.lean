module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.TypeTags.Basic

@[expose] public section

namespace B0192

variable {G : Type*} [Group G]

def invertibleElements (C : Submonoid G) : Subgroup G where
  carrier := {x | x ∈ C ∧ x⁻¹ ∈ C}
  one_mem' := ⟨C.one_mem, by rw [inv_one]; exact C.one_mem⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨C.mul_mem ha hb, by rw [mul_inv_rev]; exact C.mul_mem hb' ha'⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨ha', by rw [inv_inv]; exact ha⟩

def nonnegativeSubmonoid (C : Submonoid G) {H : Subgroup G} (χ : H →* Multiplicative ℤ) :
    Submonoid G where
  carrier := {x | x ∈ C ∧ (x⁻¹ ∈ C → ∃ h : x ∈ H, 0 ≤ (χ ⟨x, h⟩).toAdd)}
  one_mem' := by
    refine ⟨C.one_mem, fun _ => ⟨H.one_mem, ?_⟩⟩
    change 0 ≤ (χ 1).toAdd
    rw [map_one, toAdd_one]
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨C.mul_mem hx hy, fun h => ?_⟩
    have hu : x⁻¹ ∈ C := by
      have hh := C.mul_mem hy h
      rwa [mul_inv_rev, mul_inv_cancel_left] at hh
    have hv : y⁻¹ ∈ C := by
      have hh := C.mul_mem h hx
      rwa [mul_inv_rev, inv_mul_cancel_right] at hh
    obtain ⟨hxH, ha⟩ := hx' hu
    obtain ⟨hyH, hb⟩ := hy' hv
    refine ⟨H.mul_mem hxH hyH, ?_⟩
    change 0 ≤ (χ (⟨x, hxH⟩ * ⟨y, hyH⟩)).toAdd
    rw [map_mul, toAdd_mul]
    exact add_nonneg ha hb

theorem mem_invertibleElements_nonnegativeSubmonoid (C : Submonoid G) {H : Subgroup G}
    (hH : H ≤ invertibleElements C) (χ : H →* Multiplicative ℤ) (x : G) :
    x ∈ invertibleElements (nonnegativeSubmonoid C χ) ↔ ∃ h : x ∈ H, χ ⟨x, h⟩ = 1 := by
  constructor
  · rintro ⟨⟨hx, hp⟩, ⟨hy, hn⟩⟩
    obtain ⟨h, ha⟩ := hp hy
    obtain ⟨h', hb⟩ := hn (by rwa [inv_inv])
    change 0 ≤ (χ (⟨x, h⟩ : H)⁻¹).toAdd at hb
    rw [map_inv, toAdd_inv] at hb
    exact ⟨h, Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)⟩
  rintro ⟨h, he⟩
  refine ⟨⟨(hH h).1, fun _ => ⟨h, by rw [he, toAdd_one]⟩⟩,
    (hH h).2, fun _ => ⟨H.inv_mem h, ?_⟩⟩
  change 0 ≤ (χ (⟨x, h⟩ : H)⁻¹).toAdd
  rw [map_inv, he, inv_one, toAdd_one]

theorem mem_nonnegativeSubmonoid_or_inv (C : Submonoid G) {H : Subgroup G}
    (χ : H →* Multiplicative ℤ) (x : G) (hx : x ∈ C ∨ x⁻¹ ∈ C)
    (hu : x ∈ invertibleElements C → x ∈ H) :
    x ∈ nonnegativeSubmonoid C χ ∨ x⁻¹ ∈ nonnegativeSubmonoid C χ := by
  by_cases h : x ∈ C
  · by_cases hi : x⁻¹ ∈ C
    · have hH := hu ⟨h, hi⟩
      rcases le_total 0 (χ ⟨x, hH⟩).toAdd with hp | hn
      · exact Or.inl ⟨h, fun _ => ⟨hH, hp⟩⟩
      refine Or.inr ⟨hi, fun _ => ⟨H.inv_mem hH, ?_⟩⟩
      change 0 ≤ (χ (⟨x, hH⟩ : H)⁻¹).toAdd
      rw [map_inv, toAdd_inv]
      omega
    exact Or.inl ⟨h, fun h => (hi h).elim⟩
  exact Or.inr ⟨hx.resolve_left h, fun hi => (h (inv_inv x ▸ hi)).elim⟩

end B0192

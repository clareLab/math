module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Order.Defs.LinearOrder

@[expose] public section

namespace B0171

noncomputable section

variable {G : Type*} [Group G]

structure IsPositiveCone (P : Set G) : Prop where
  mul_mem : ∀ a ∈ P, ∀ b ∈ P, a * b ∈ P
  one_notMem : (1 : G) ∉ P
  mem_or_inv_mem : ∀ a : G, a ≠ 1 → a ∈ P ∨ a⁻¹ ∈ P
  conj_mem : ∀ a ∈ P, ∀ g : G, g * a * g⁻¹ ∈ P

namespace IsPositiveCone

variable {P : Set G} (hP : IsPositiveCone P)
include hP

theorem not_mem_and_inv_mem (a : G) (ha : a ∈ P) (hi : a⁻¹ ∈ P) : False :=
  hP.one_notMem (by simpa using hP.mul_mem a ha a⁻¹ hi)

abbrev linearOrder : LinearOrder G where
  le a b := a = b ∨ a⁻¹ * b ∈ P
  lt a b := a⁻¹ * b ∈ P
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | hab
    · exact hbc
    rcases hbc with rfl | hbc
    · exact Or.inr hab
    exact Or.inr (by simpa [mul_assoc] using hP.mul_mem _ hab _ hbc)
  le_antisymm a b hab hba := by
    rcases hab with rfl | hab
    · rfl
    rcases hba with rfl | hba
    · rfl
    exact (hP.not_mem_and_inv_mem _ hab (by simpa using hba)).elim
  le_total a b := by
    by_cases h : a⁻¹ * b = 1
    · exact Or.inl (Or.inl (inv_mul_eq_one.mp h))
    rcases hP.mem_or_inv_mem _ h with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr (Or.inr (by simpa using h'))
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact hP.one_notMem (by simpa using h)
      · exact hP.not_mem_and_inv_mem _ h (by simpa using h')
    · rintro ⟨h1 | h1, h2⟩
      · exact (h2 (Or.inl h1.symm)).elim
      · exact h1
  toDecidableLE := Classical.decRel _

theorem mulLeftStrictMono : letI := hP.linearOrder; MulLeftStrictMono G := by
  let := hP.linearOrder
  refine ⟨?_⟩
  intro c a b h
  have h' : a⁻¹ * b ∈ P := h
  show (c * a)⁻¹ * (c * b) ∈ P
  simpa [mul_assoc] using h'

theorem mulRightStrictMono : letI := hP.linearOrder; MulRightStrictMono G := by
  let := hP.linearOrder
  refine ⟨?_⟩
  intro c a b h
  have h' : a⁻¹ * b ∈ P := h
  show (a * c)⁻¹ * (b * c) ∈ P
  have := hP.conj_mem _ h' c⁻¹
  simpa [mul_assoc] using this

end IsPositiveCone

theorem pow_ne_one_of_biOrdered [LinearOrder G] [MulLeftStrictMono G] [MulRightStrictMono G]
    {g : G} (hg : g ≠ 1) {n : ℕ} (hn : 0 < n) : g ^ n ≠ 1 := by
  have := mulLeftMono_of_mulLeftStrictMono G
  rcases lt_or_gt_of_ne hg with h | h
  · exact (pow_lt_one' h hn.ne').ne
  · exact (one_lt_pow' h hn.ne').ne'

end

end B0171

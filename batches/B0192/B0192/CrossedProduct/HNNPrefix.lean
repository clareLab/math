module

public import B0192.CrossedProduct.AmalgamPower
public import B0192.CrossedProduct.HNNLetter

public section

namespace B0192

universe u

variable {G : Type u} [Group G]

theorem injOn_four_prefixes (g : ℕ × Bool → G) (a t : G) (ha : a ≠ 1)
    (L : Subgroup G) (hl : a ∈ L) (ht : t ∉ L)
    (h₁ : g (0, false) = a) (h₂ : g (0, true) = a * t)
    (h₃ : g (1, false) = t) (h₄ : g (1, true) = 1) :
    Set.InjOn g ↑(Finset.range 2 ×ˢ (Finset.univ : Finset Bool)) := by
  have hn : t ≠ 1 := fun h => ht (h.symm ▸ L.one_mem)
  have he : a ≠ t := fun h => ht (h ▸ hl)
  have hp : a * t ≠ 1 := fun h => ht (by rw [eq_inv_of_mul_eq_one_right h]; exact L.inv_mem hl)
  have hq : a * t ≠ t := fun h => ha (mul_eq_right.mp h)
  have hr : a * t ≠ a := fun h => hn (mul_eq_left.mp h)
  rintro ⟨i, u⟩ hi ⟨j, v⟩ hj huv
  have hi' : i < 2 := Finset.mem_range.mp (Finset.mem_product.mp hi).1
  have hj' : j < 2 := Finset.mem_range.mp (Finset.mem_product.mp hj).1
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    cases u <;> cases v <;>
    simp only [h₁, h₂, h₃, h₄] at huv <;> first | rfl | exact False.elim (by
      first | exact ha huv | exact ha huv.symm | exact hn huv | exact hn huv.symm
            | exact he huv | exact he huv.symm | exact hp huv | exact hp huv.symm
            | exact hq huv | exact hq huv.symm | exact hr huv | exact hr huv.symm)

theorem injOn_conjugacy_prefixes {A : Type u} [Group A] {l : A →* G} {t : G} {a b : A}
    (h : IsHNN l t (fun x y => x = a ∧ y = b)) (hi : Function.Injective l)
    (ha : a ≠ 1) (g : ℕ × Bool → G) (h₁ : g (0, false) = l a)
    (h₂ : g (0, true) = l a * t) (h₃ : g (1, false) = l a * t * (l b)⁻¹)
    (h₄ : g (1, true) = 1) :
    Set.InjOn g ↑(Finset.range 2 ×ˢ (Finset.univ : Finset Bool)) := by
  have ht : t ∉ l.range := by
    intro ht
    exact h.ne 1 (QuotientGroup.mk_mul_of_mem 1 ht).symm
  rw [h.eq a b ⟨rfl, rfl⟩, mul_inv_cancel_right] at h₃
  exact injOn_four_prefixes g (l a) t (fun he => ha (hi (he.trans (map_one _).symm)))
    l.range ⟨a, rfl⟩ ht h₁ h₂ h₃ h₄

end B0192

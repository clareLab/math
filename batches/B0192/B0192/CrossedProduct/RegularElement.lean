module

public import B0192.LocallyIndicable.UniqueProducts
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

public section

namespace B0192

open MonoidAlgebra

variable {G H R : Type*} [Group G] [Group H] [Ring R] [NoZeroDivisors R]

theorem mul_ne_zero_of_injOn_support [UniqueProds H] (π : G →* H)
    {x y : MonoidAlgebra R G} (hx : x ≠ 0) (hy : y ≠ 0)
    (hi : Set.InjOn π x.coeff.support ∨ Set.InjOn π y.coeff.support) : x * y ≠ 0 := by
  classical
  have ha := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hx)
  have hb := Finsupp.support_nonempty_iff.mpr (mt coeff_eq_zero.mp hy)
  obtain ⟨_, hx', _, hy', hu⟩ :=
    UniqueProds.uniqueMul_of_nonempty (ha.image π) (hb.image π)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
  have he : UniqueMul x.coeff.support y.coeff.support a b := by
    intro i j h₁ h₂ h
    have hh := hu (Finset.mem_image_of_mem π h₁) (Finset.mem_image_of_mem π h₂)
      (by rw [← map_mul, h, map_mul])
    rcases hi with hi | hi
    · have hia := hi h₁ ha hh.1
      exact ⟨hia, mul_left_cancel (h.trans (by rw [hia]))⟩
    · have hj := hi h₂ hb hh.2
      exact ⟨mul_right_cancel (h.trans (by rw [hj])), hj⟩
  have hh := coeff_mul_mul_of_uniqueMul he
  intro h
  rw [h, coeff_zero, Finsupp.zero_apply] at hh
  exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb) hh.symm

theorem injective_mul_of_injOn_support (π : G →* H) (hh : IsLocallyIndicable H)
    {y : MonoidAlgebra R G} (hy : y ≠ 0) (hi : Set.InjOn π y.coeff.support) :
    Function.Injective fun x : MonoidAlgebra R G => x * y := by
  let _ := hh.uniqueProds
  intro a b hab
  by_contra hn
  exact mul_ne_zero_of_injOn_support π (sub_ne_zero.mpr hn) hy (.inr hi)
    ((sub_mul a b y).trans (sub_eq_zero.mpr hab))

theorem injective_left_mul_of_injOn_support (π : G →* H) (hh : IsLocallyIndicable H)
    {x : MonoidAlgebra R G} (hx : x ≠ 0) (hi : Set.InjOn π x.coeff.support) :
    Function.Injective fun y : MonoidAlgebra R G => x * y := by
  let _ := hh.uniqueProds
  intro a b hab
  by_contra hn
  exact mul_ne_zero_of_injOn_support π hx (sub_ne_zero.mpr hn) (.inl hi)
    ((mul_sub x a b).trans (sub_eq_zero.mpr hab))

end B0192

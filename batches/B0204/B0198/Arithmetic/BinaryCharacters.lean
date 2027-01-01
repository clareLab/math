module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.GroupTheory.Index

public section

namespace B0198.Arithmetic

variable {G : Type*} [CommGroup G]

theorem exists_binary_character (h : ∀ x : G, x ^ 2 = 1) (x : G) (hx : x ≠ 1) :
    ∃ χ : G →* Multiplicative (ZMod 2), χ x ≠ 1 := by
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (fun y => by
    rw [two_nsmul]
    exact Additive.toMul.injective ((sq y.toMul).symm.trans (h y.toMul)))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2)
    (show Additive.ofMul x ≠ 0 from fun e => hx (congrArg Additive.toMul e))
  let χ : G →* Multiplicative (ZMod 2) :=
    { toFun := fun y => Multiplicative.ofAdd (f (Additive.ofMul y))
      map_one' := by simp
      map_mul' := by intro y z; simp }
  exact ⟨χ, fun e => hf (congrArg Multiplicative.toAdd e)⟩

theorem card_le_two_of_unique_character (h : ∀ x : G, x ^ 2 = 1)
    (hu : ∀ χ ψ : G →* Multiplicative (ZMod 2), χ ≠ 1 → ψ ≠ 1 → χ = ψ) :
    Nat.card G ≤ 2 := by
  rcases subsingleton_or_nontrivial G with ht | ht
  · rw [Nat.card_eq_one_iff_unique.mpr ⟨ht, inferInstance⟩]
    decide
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨χ, hχ⟩ := exists_binary_character h x hx
  have hi : Function.Injective χ := by
    intro x y he
    by_contra hn
    obtain ⟨ψ, hψ⟩ := exists_binary_character h (x / y) (mt div_eq_one.mp hn)
    have e := hu χ ψ (fun hh => hχ (by rw [hh]; rfl)) (fun hh => hψ (by rw [hh]; rfl))
    exact hψ (by rw [← e, map_div, he, div_self'])
  have he := Nat.card_le_card_of_injective (fun x => (χ x).toAdd)
    (Multiplicative.toAdd.injective.comp hi)
  rwa [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at he

end B0198.Arithmetic

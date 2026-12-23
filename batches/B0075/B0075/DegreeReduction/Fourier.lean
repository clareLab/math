module

public import B0075.Gowers.Phase
public import B0075.Rank.TopForm
public import B0075.Polynomial.Morphism
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

namespace B0075

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

variable {Q : ℕ} [NeZero Q] {b : ℕ}

def character (a y : Fin b → ZMod Q) : UnitAddCircle := ZMod.toAddCircle (∑ i, a i * y i)

theorem character_add (a y y' : Fin b → ZMod Q) :
    character a (y + y') = character a y + character a y' := by
  simp only [character, Pi.add_apply, mul_add, sum_add_distrib, map_add]

theorem character_zero (a : Fin b → ZMod Q) : character a 0 = 0 := by
  simp [character, map_zero]

theorem character_sub (a y y' : Fin b → ZMod Q) :
    character a (y - y') = character a y - character a y' := by
  have h := character_add a (y - y') y'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem character_zsmul (c : ℤ) (a y : Fin b → ZMod Q) :
    character (c • a) y = c • character a y := by
  simp only [character, Pi.smul_apply, zsmul_eq_mul, mul_assoc, ← mul_sum]
  rw [toAddCircle_intCast_mul]

theorem isNonclassicalPoly_character {V : Type*} [AddCommGroup V] {D : ℕ}
    {P : V → Fin b → ZMod Q} (hP : ∀ i, IsNonclassicalPoly D (fun z => P z i))
    (a : Fin b → ZMod Q) : IsNonclassicalPoly D (fun z => character a (P z)) := by
  have h : IsNonclassicalPoly D (fun z => ∑ i, AddMonoidHom.mulLeft (a i) (P z i)) :=
    IsNonclassicalPoly.sum univ fun i _ => (hP i).addMonoidHom_comp _
  exact h.addMonoidHom_comp (ZMod.toAddCircle (N := Q))

theorem sum_toAddCircle_character (y : Fin b → ZMod Q) :
    ∑ a : Fin b → ZMod Q, (AddCircle.toCircle (character a y) : ℂ) =
      if y = 0 then (Fintype.card (Fin b → ZMod Q) : ℂ) else 0 := by
  classical
  have hsym : ∀ a : Fin b → ZMod Q, character a y = ZMod.toAddCircle (∑ i, y i * a i) := fun a => by
    simp only [character, mul_comm]
  let ψ : AddChar (Fin b → ZMod Q) ℂ :=
    { toFun := fun a => (AddCircle.toCircle (character a y) : ℂ)
      map_zero_eq_one' := by
        rw [hsym]
        simp [map_zero]
      map_add_eq_mul' := fun a a' => by
        simp only [hsym, Pi.add_apply, mul_add, sum_add_distrib, map_add]
        exact coe_toCircle_add _ _ }
  have hψ : ∀ a, ψ a = (AddCircle.toCircle (character a y) : ℂ) := fun a => rfl
  simp only [← hψ]
  split_ifs with hy
  · subst hy
    have h1 : ∀ a, ψ a = 1 := fun a => by
      rw [hψ, character_zero, coe_toCircle_zero]
    simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (funext h)
    have hne : ψ ≠ 0 := by
      intro h1
      have h2 : ψ (Pi.single i 1) = 1 := by rw [h1]; rfl
      rw [hψ, hsym] at h2
      have h3 : ∑ j, y j * (Pi.single i (1 : ZMod Q) : Fin b → ZMod Q) j = y i := by
        rw [Fintype.sum_eq_single i fun j hj => by simp [hj]]
        simp
      rw [h3, ← coe_toCircle_zero] at h2
      have h4 := AddCircle.injective_toCircle one_ne_zero (Subtype.ext h2)
      exact hi (ZMod.toAddCircle_eq_zero.1 h4)
    exact AddChar.sum_eq_zero_iff_ne_zero.2 hne

theorem indicator_eq_sum_character (y y₀ : Fin b → ZMod Q) :
    (if y = y₀ then (1 : ℂ) else 0) = (Fintype.card (Fin b → ZMod Q) : ℂ)⁻¹ *
      ∑ a : Fin b → ZMod Q, (AddCircle.toCircle (character a (y - y₀)) : ℂ) := by
  rw [sum_toAddCircle_character]
  by_cases h : y = y₀
  · simp [h]
  · simp [h, sub_eq_zero]

end

end B0075

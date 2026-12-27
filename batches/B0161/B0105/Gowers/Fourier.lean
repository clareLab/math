module

public import B0105.Gowers.Inverse

@[expose] public section

namespace B0105

open B0055 B0055.Statements
open B0057 hiding toCircle toCircle_add toCircle_zero toCircleHom toCircleHom_apply
  mixedDiff_comp_add
  mixedDiff_comp_hom mixedDiff_single cubeDiff_eq_mixedDiff

open Finset
open scoped BigOperators ComplexConjugate

section

variable {Z Z' A A' : Type*} [AddCommGroup Z] [AddCommGroup Z'] [AddCommGroup A]
  [AddCommGroup A']

theorem isNonclassicalPoly_const (D : ℕ) (c : A) : IsNonclassicalPoly D (fun _ : Z => c) :=
  fun h x => by
  rw [cubeDiff_eq_mixedDiff]
  exact B0055.mixedDiff_const c h univ_nonempty x

theorem IsNonclassicalPoly.comp_addMonoidHom {D : ℕ} {f : Z → A} (hf : IsNonclassicalPoly D f)
    (L : Z' →+ Z) (c : Z) : IsNonclassicalPoly D (fun y => f (L y + c)) := fun h x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_add, ← cubeDiff_eq_mixedDiff]
  exact hf _ _

theorem IsNonclassicalPoly.addMonoidHom_comp {D : ℕ} {f : Z → A} (hf : IsNonclassicalPoly D f)
    (χ : A →+ A') : IsNonclassicalPoly D (fun x => χ (f x)) := fun h x => by
  rw [cubeDiff_eq_mixedDiff, mixedDiff_comp_hom, ← cubeDiff_eq_mixedDiff, hf h x, map_zero]

end

noncomputable section

variable {Q : ℕ} [NeZero Q] {b : ℕ}

def character (a y : Fin b → ZMod Q) : UnitAddCircle := toCircle Q (∑ i, a i * y i)

theorem character_add (a y y' : Fin b → ZMod Q) :
    character a (y + y') = character a y + character a y' := by
  simp only [character, Pi.add_apply, mul_add, sum_add_distrib, toCircle_add]

omit [NeZero Q] in
theorem character_zero (a : Fin b → ZMod Q) : character a 0 = 0 := by
  simp [character, toCircle_zero]

theorem character_sub (a y y' : Fin b → ZMod Q) :
    character a (y - y') = character a y - character a y' := by
  have h := character_add a (y - y') y'
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem character_zsmul (c : ℤ) (a y : Fin b → ZMod Q) :
    character (c • a) y = c • character a y := by
  simp only [character, Pi.smul_apply, zsmul_eq_mul, mul_assoc, ← mul_sum]
  rw [toCircle_intCast_mul]

theorem character_eq_hom (a : Fin b → ZMod Q) (y : Fin b → ZMod Q) :
    character a y = toCircleHom Q (∑ i, AddMonoidHom.mulLeft (a i) (y i)) := by
  rfl

theorem isNonclassicalPoly_character {V : Type*} [AddCommGroup V] {D : ℕ}
    {P : V → Fin b → ZMod Q} (hP : ∀ i, IsNonclassicalPoly D (fun z => P z i))
    (a : Fin b → ZMod Q) : IsNonclassicalPoly D (fun z => character a (P z)) := by
  have h : IsNonclassicalPoly D (fun z => ∑ i, AddMonoidHom.mulLeft (a i) (P z i)) :=
    IsNonclassicalPoly.sum univ fun i _ => IsNonclassicalPoly.addMonoidHom_comp (hP i) _
  simpa only [character_eq_hom] using IsNonclassicalPoly.addMonoidHom_comp h (toCircleHom Q)

theorem sum_toCircle_character (y : Fin b → ZMod Q) :
    ∑ a : Fin b → ZMod Q, (AddCircle.toCircle (character a y) : ℂ) =
      if y = 0 then (Fintype.card (Fin b → ZMod Q) : ℂ) else 0 := by
  classical
  have hsym : ∀ a : Fin b → ZMod Q, character a y = toCircle Q (∑ i, y i * a i) := fun a => by
    simp only [character, mul_comm]
  let ψ : AddChar (Fin b → ZMod Q) ℂ :=
    { toFun := fun a => (AddCircle.toCircle (character a y) : ℂ)
      map_zero_eq_one' := by
        rw [hsym]
        simp [toCircle_zero]
      map_add_eq_mul' := fun a a' => by
        simp only [hsym, Pi.add_apply, mul_add, sum_add_distrib, toCircle_add]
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
      exact hi ((toCircle_eq_zero_iff _).1 h4)
    exact AddChar.sum_eq_zero_iff_ne_zero.2 hne

theorem indicator_eq_sum_character (y y₀ : Fin b → ZMod Q) :
    (if y = y₀ then (1 : ℂ) else 0) = (Fintype.card (Fin b → ZMod Q) : ℂ)⁻¹ *
      ∑ a : Fin b → ZMod Q, (AddCircle.toCircle (character a (y - y₀)) : ℂ) := by
  rw [sum_toCircle_character]
  by_cases h : y = y₀
  · simp [h]
  · simp [h, sub_eq_zero]

end

end B0105

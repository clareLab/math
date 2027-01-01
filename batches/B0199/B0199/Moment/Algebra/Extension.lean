module

public import B0199.Moment.Algebra.Conditions
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

public section

namespace B0199.Moment.Algebra

theorem formPreservingExtension : FormPreservingExtension := by
  intro G _ R _ _ M _ _ β ρ κ F hs hρ hmul h1 hκ hκ1 hF
  have h2 : (2 : R) * ⅟2 = 1 := mul_invOf_self 2
  have F1 : F 1 = 0 := by
    have e := hF 1 1
    rw [one_mul, h1, LinearMap.id_apply] at e
    exact left_eq_add.mp e
  refine ⟨fun g h X => ?_, fun X => ?_, fun g X X' => ?_⟩
  · obtain ⟨a, y, c⟩ := X
    simp only [xiAction, hmul, hF, hκ, LinearMap.comp_apply, map_add, map_smul,
      LinearMap.add_apply, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, ?_, trivial⟩
    · rw [hρ g (F h) (ρ h y), hρ g (F h) (F h), hs (ρ g (F h)) (F g)]
      linear_combination (-(c * β (F g) (ρ g (F h)))) * h2
    · rw [smul_add]
      abel
  · obtain ⟨a, y, c⟩ := X
    simp [xiAction, h1, hκ1, F1]
  · obtain ⟨a, y, c⟩ := X
    obtain ⟨a', y', c'⟩ := X'
    simp only [xiAction, xiForm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hρ g y y', hs (ρ g y) (F g)]
    linear_combination (-(c * c' * β (F g) (F g))) * h2

theorem mergingRules : MergingRules := by
  intro G _ R _ _ M _ _ β ρ κ F Y α u hF
  constructor
  · intro H g h
    have e := H g h
    simp only [xiAction, Prod.mk_add_mk, Prod.mk.injEq, map_sub, map_smul,
      smul_eq_mul] at e
    obtain ⟨ea, ey, eu⟩ := e
    have hu : u (g * h) = u g + u h := by linear_combination -eu
    refine ⟨hu, ?_, ?_⟩
    · rw [hu, hF] at ey
      linear_combination (norm := module) ey
    · rw [ea]
      simp only [map_sub, map_smul, smul_eq_mul]
      ring
  · intro H g h
    obtain ⟨hu, hy, ha⟩ := H g h
    simp only [xiAction, Prod.mk_add_mk, Prod.mk.injEq, map_sub, map_smul,
      smul_eq_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha]
      simp only [map_sub, map_smul, smul_eq_mul]
      ring
    · rw [hu, hy, hF]
      module
    · rw [hu]
      ring

end B0199.Moment.Algebra

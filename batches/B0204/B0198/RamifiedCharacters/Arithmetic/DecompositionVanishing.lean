module

public import B0198.RamifiedCharacters.Arithmetic.DecompositionAutomaticContinuity
public import B0198.RamifiedCharacters.Arithmetic.DecompositionImage
public import B0198.RamifiedCharacters.Descent.BinaryTranslation

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField Multiplicative
open scoped Pointwise

theorem coefficient_translation_disjoint {I M : Type} [DecidableEq I] [AddCommGroup M]
    (l : List I) (f : Finset I → M) (t : Finset I) (avoid : ∀ i ∈ l, i ∉ t) :
    coefficientTranslation l f t = f t := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [coefficientTranslation, ite_eq_right (avoid i List.mem_cons_self)]
    exact ih fun j hj => avoid j (List.mem_cons_of_mem _ hj)

theorem decomposition_vanishing : Statements.DecompositionVanishing := by
  intro F L _ _ _ _ _ p P odd prime lies D x y hx mx hy I M V _ _ _ _ _ s τ l S v f
    hf unit avoid test vx ι inj c read face
  have fx : f x.val = 0 := by
    funext t
    change f x.val t = 0
    by_cases ht : t ⊆ s
    · by_cases he : t = ∅
      · rw [he, hf.2.2.2.1, vx]
      exact hf.2.2.2.2 _ test t ht he
    exact hf.1 _ _ ht
  have fy : f y.val = 0 := by
    funext t
    change f y.val t = 0
    by_cases ht : t ⊆ s
    · apply inj
      have z : alternatingSum c t = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [face u ((Finset.mem_powerset.mp hu).trans ht), smul_zero]
      rw [read _ ht, scaledDifference, z, smul_zero, map_zero]
    exact hf.1 _ _ ht
  have add (g h : D) : f (g * h).val = f g.val + f h.val := by
    funext t
    rw [Pi.add_apply, Subgroup.coe_mul]
    by_cases ht : t ⊆ s
    · rw [hf.2.2.1 _ _ _ ht, unit g, coefficient_translation_disjoint]
      exact fun i hi hit => avoid g i hi (ht hit)
    rw [hf.1 _ _ ht, hf.1 _ _ ht, hf.1 _ _ ht, add_zero]
  let r : D →* Multiplicative (Finset I → M) :=
    { toFun := fun g => ofAdd (f g.val)
      map_one' := by
        have h := add 1 1
        rw [one_mul, left_eq_add] at h
        rw [h]
        rfl
      map_mul' := fun g h => congrArg ofAdd (add g h) }
  have ann (w : Multiplicative (Finset I → M)) : w ^ (2 ^ 1 : ℕ) = 1 := by
    rw [pow_one, sq]
    exact congrArg ofAdd (binary_sum w.toAdd)
  have lc := decomposition_automatic_continuity F L p P odd prime lies 1 ann r
  intro g
  obtain ⟨i, j, e⟩ := (decomposition_image F L p P odd prime lies x y hx mx hy 1 ann r lc).2 g
  rw [show r x = 1 from congrArg ofAdd fx, show r y = 1 from congrArg ofAdd fy,
    one_pow, one_pow, one_mul] at e
  exact congrArg toAdd e

end B0198.RamifiedCharacters

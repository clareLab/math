module

public import B0107.Basic.Coordinates

@[expose] public section

namespace B0107

open Finset

theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem zmod_two_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 :=
  (zmod_two_eq_zero_or_one a).resolve_left h

theorem agreement_eq {k : ℕ} (x y : Point k) (j : Coordinate k) :
    agreement x y j = if x j = y j then 1 else 0 := by
  unfold agreement
  generalize x j = a
  generalize y j = b
  revert a b
  decide

def oddOffsetRestriction {k : ℕ} (i : Coordinate k) (x : Point k) : Fin k → ZMod 2 :=
  fun t => x (i + 1 + 2 * ((t : ℕ) : Coordinate k))

theorem agreementProduct_eq_prod {k : ℕ} (x y : Point k) (i : Coordinate k) :
    agreementProduct x y i = ∏ t ∈ range k, agreement x y (i + 1 + 2 * (t : Coordinate k)) :=
  prod_oddOffsets k i _

theorem agreementProduct_eq {k : ℕ} (x y : Point k) (i : Coordinate k) :
    agreementProduct x y i =
      if oddOffsetRestriction i x = oddOffsetRestriction i y then 1 else 0 := by
  rw [agreementProduct_eq_prod]
  simp only [agreement_eq, prod_boole]
  refine if_congr ⟨fun h => funext fun t => h t (mem_range.2 t.2), fun h t ht => ?_⟩ rfl rfl
  exact congrFun h ⟨t, mem_range.1 ht⟩

theorem agreementProduct_eq_one_iff {k : ℕ} (x y : Point k) (i : Coordinate k) :
    agreementProduct x y i = 1 ↔ oddOffsetRestriction i x = oddOffsetRestriction i y := by
  rw [agreementProduct_eq]
  split_ifs with h <;> simp [h]

theorem agreementProduct_eq_zero_or_one {k : ℕ} (x y : Point k) (i : Coordinate k) :
    agreementProduct x y i = 0 ∨ agreementProduct x y i = 1 :=
  zmod_two_eq_zero_or_one _

theorem agreementProduct_self {k : ℕ} (y : Point k) (i : Coordinate k) :
    agreementProduct y y i = 1 :=
  (agreementProduct_eq_one_iff y y i).2 rfl

theorem prod_agreement {k : ℕ} (x y : Point k) :
    ∏ j, agreement x y j = if x = y then 1 else 0 := by
  simp only [agreement_eq, prod_boole, mem_univ, true_implies]
  exact if_congr ⟨fun h => funext h, fun h j => congrFun h j⟩ rfl rfl

end B0107

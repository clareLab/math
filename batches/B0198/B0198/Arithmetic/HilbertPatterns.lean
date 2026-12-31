module

public import B0198.Arithmetic.LocalNormIndices

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem hilbertSymbol_eq_zero (a b : Kˣ) (v : Place K) :
    hilbertSymbol a b v = 0 ↔ localNorm a b v := by
  simp [hilbertSymbol]

theorem hilbertSymbol_split (a b : Kˣ) (v : Place K) (h : ¬ nonsplit a v) :
    hilbertSymbol a b v = 0 :=
  (hilbertSymbol_eq_zero _ _ _).mpr (localNorm_symm _ _ _ (localNorm_of_square_right _ _ _ h))

theorem nonsplit_not_square (a : Kˣ) (v : Place K) (h : nonsplit a v) :
    ¬ IsSquare a.val := by
  intro he
  cases v with
  | inl p => exact h (he.map (algebraMap K (p.adicCompletion K)))
  | inr w => exact h (he.map (algebraMap K w.Completion))

noncomputable def nonsplitPlaces (a : Kˣ) (S : Finset (PrimeIdeal K)) :=
  (allPlaces S).filter (nonsplit a)

theorem hilbertSymbol_surjective (a : Kˣ) (S : Finset (PrimeIdeal K)) :
    Function.Surjective (fun b : Kˣ => fun v : nonsplitPlaces a S =>
      hilbertSymbol a b v.val) := by
  intro f
  choose! g hg using exists_local_nonNorm a
  let t (v : Place K) : Kˣ := if h : v ∈ nonsplitPlaces a S then
    if f ⟨v, h⟩ = 0 then 1 else g v else 1
  obtain ⟨x, hx⟩ := exists_localNorm_pattern a S t
  refine ⟨x, funext fun v => ?_⟩
  obtain ⟨hv, hn⟩ := mem_filter.mp v.property
  have he := hx v.val hv
  simp only [t, dite_eq_left v.property] at he
  change hilbertSymbol a x v.val = _
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (f v) with e | e
  · rw [e, hilbertSymbol_eq_zero, he, ite_eq_left e]
    exact localNorm_one _ _
  · rw [e, hilbertSymbol, he, ite_eq_right (show f v ≠ 0 by rw [e]; decide), ite_eq_right (hg _ hn)]

theorem localNorm_of_same_pattern (a : Kˣ) (S : Finset (PrimeIdeal K))
    (hi : (localNormSubgroup a (allPlaces S)).index = 2 ^ (nonsplitPlaces a S).card)
    (x y : Kˣ) (he : ∀ v ∈ nonsplitPlaces a S, localNorm a x v ↔ localNorm a y v) :
    x⁻¹ * y ∈ localNormSubgroup a (allPlaces S) := by
  let U := nonsplitPlaces a S
  let N := localNormSubgroup a (allPlaces S)
  let f (z : Kˣ) (v : U) := hilbertSymbol a z v.val
  have hf (z t : Kˣ) (h : z⁻¹ * t ∈ N) : f z = f t := by
    funext v
    unfold f hilbertSymbol
    rw [localNorm_iff_of_mul a z t _ (h v.val (mem_filter.mp v.property).1)]
  let F : Kˣ ⧸ N → U → ZMod 2 := Quotient.lift f fun z t h => hf z t (QuotientGroup.eq.mp
    (show (QuotientGroup.mk z : Kˣ ⧸ N) = QuotientGroup.mk t from Quotient.sound h))
  have hs : Function.Surjective F := by
    intro w
    obtain ⟨z, hz⟩ := hilbertSymbol_surjective a S w
    exact ⟨QuotientGroup.mk z, hz⟩
  have : Finite (Kˣ ⧸ N) := Subgroup.finiteIndex_iff_finite_quotient.mp
    (localNormSubgroup_finiteIndex a S)
  have hc : Nat.card (Kˣ ⧸ N) = Nat.card (U → ZMod 2) := by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
      Nat.card_eq_fintype_card (α := U), Fintype.card_coe]
    exact hi
  apply QuotientGroup.eq.mp
  apply ((Nat.bijective_iff_surjective_and_card F).mpr ⟨hs, hc⟩).1
  change f x = f y
  funext v
  unfold f hilbertSymbol
  rw [he v.val v.property]

end B0198.Arithmetic

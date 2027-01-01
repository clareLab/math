module

public import B0198.Arithmetic.NormRelation

public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] (a : Kˣ) (S : Finset (PrimeIdeal K))

theorem normRelation_exists (hi : (normUnitSubgroup a S).index = 2) :
    ∃ V, normRelation a S V := by
  let H := normUnitSubgroup a S
  let f (x : Kˣ) : ZMod 2 := if x ∈ H then 0 else 1
  have hm (x y : Kˣ) : f (x * y) = f x + f y := by
    change H.index = 2 at hi
    unfold f
    rw [Subgroup.mul_mem_iff_of_index_two hi]
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;>
      simp [hx, hy, show (1 : ZMod 2) + 1 = 0 by decide]
  choose b hb using hilbertSymbol_single a S
  let U := nonsplitPlaces a S
  let V := U.filter fun v => f (b v) = 1
  have e (x : Kˣ) : f x = ∑ v ∈ V, hilbertSymbol a x v := by
    let A := U.filter fun v => hilbertSymbol a x v = 1
    have he (v : Place K) (hv : v ∈ U) :
        hilbertSymbol a (∏ p ∈ A, b p) v = hilbertSymbol a x v := by
      rw [hilbertSymbol_prod, sum_congr rfl fun p _ => hb p v hv, sum_ite_eq]
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (hilbertSymbol a x v)
        with h | h <;> simp [A, hv, h]
    have hn : x * (∏ p ∈ A, b p) ∈ H := by
      apply Subgroup.mem_sup_left
      rw [localNormSubgroup_mem]
      intro v hv
      rw [hilbertSymbol_mul, he v hv]
      exact (show ∀ z : ZMod 2, z + z = 0 by decide) _
    have ht : f x = f (∏ p ∈ A, b p) := by
      unfold f
      have hh := (Subgroup.mul_mem_iff_of_index_two hi).mp hn
      exact if_congr hh rfl rfl
    have hf (B : Finset (Place K)) : f (∏ p ∈ B, b p) = ∑ p ∈ B, f (b p) := by
      induction B using Finset.induction_on with
      | empty => simp [f]
      | @insert p B h ih => rw [prod_insert h, hm, ih, sum_insert h]
    rw [ht, hf]
    unfold A V
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun v _ => ?_
    have h (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
    rcases h (f (b v)) with h₁ | h₁ <;> rcases h (hilbertSymbol a x v) with h₂ | h₂ <;>
      simp [h₁, h₂]
  refine ⟨V, filter_subset _ _, ?_, ?_⟩
  · obtain ⟨x, hx, _⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hi
    by_contra hv
    have h := e x
    rw [not_nonempty_iff_eq_empty.mp hv, sum_empty] at h
    exact one_ne_zero ((ite_eq_right hx : f x = 1).symm.trans h)
  · intro x hx
    rw [← e]
    exact ite_eq_left (Subgroup.mem_sup_right ((mem_sUnits S x).mpr hx))

theorem normRelations_of_reciprocity (h : ∀ b : Kˣ, ∑ᶠ v, hilbertSymbol a b v = 0)
    (hi : (normUnitSubgroup a S).index = 2)
    (hS : ∀ p : PrimeIdeal K, (2 : 𝓞 K) ∈ p.asIdeal ∨ ¬ Even (ord p a) → p ∈ S) :
    let U := nonsplitPlaces a S
    ∀ V : Finset (Place K), V ⊆ U →
      ((∀ b : Kˣ, isSUnit S b → ∑ v ∈ V, hilbertSymbol a b v = 0) ↔ V = ∅ ∨ V = U) := by
  intro U V hV
  have hu (b : Kˣ) (hb : isSUnit S b) : ∑ v ∈ U, hilbertSymbol a b v = 0 := by
    exact (finsum_eq_sum_of_support_subset _
      (hilbertSymbol_support_subset a b S hS hb)).symm.trans (h b)
  constructor
  · intro hv
    rcases V.eq_empty_or_nonempty with h₀ | h₀
    · exact Or.inl h₀
    exact Or.inr (normRelation_unique a S ⟨hV, h₀, hv⟩
      ⟨Subset.refl _, h₀.mono hV, hu⟩ hi)
  · rintro (rfl | rfl)
    · simp
    · exact hu

end B0198.Arithmetic

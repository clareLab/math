module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Analysis.Complex.Cardinality

@[expose] public section

open Cardinal

namespace B0153

theorem exists_mem_forall_notMem {α ι : Type} {U : Set α} (hU : U.Infinite) (h : #ι < #U)
    (F : ι → Set α) (hF : ∀ k, (F k).Finite) : ∃ s ∈ U, ∀ k, s ∉ F k := by
  by_contra hne
  have hsub : U ⊆ ⋃ k, F k := fun s hs => by
    by_contra hn
    exact hne ⟨s, hs, fun k hk => hn (Set.mem_iUnion.mpr ⟨k, hk⟩)⟩
  rcases finite_or_infinite ι with hι | hι
  · exact hU ((Set.finite_iUnion hF).subset hsub)
  · have h1 : #(⋃ k, F k) ≤ #ι := by
      refine (mk_iUnion_le F).trans ?_
      calc #ι * ⨆ k, #(F k) ≤ #ι * ℵ₀ := by
            gcongr
            exact ciSup_le' fun k => (lt_aleph0_iff_set_finite.mpr (hF k)).le
        _ = #ι := mul_aleph0_eq (aleph0_le_mk ι)
    exact not_lt.mpr ((mk_le_mk_of_subset hsub).trans h1) h

theorem mk_sum_lt {α ι : Type} {U : Set α} (hU : U.Infinite) (h : #ι < #U) :
    #(Fin 3 ⊕ ι ⊕ ι) < #U := by
  have hU' : ℵ₀ ≤ #U := by
    have := hU.to_subtype
    exact aleph0_le_mk U
  rcases finite_or_infinite ι with hι | hι
  · exact (lt_aleph0_of_finite _).trans_le hU'
  · have h3 : #(Fin 3 ⊕ ι ⊕ ι) = #ι := by
      simp only [mk_sum, lift_id]
      rw [add_eq_self (aleph0_le_mk ι), add_comm, add_eq_max (aleph0_le_mk ι),
        max_eq_left ((lt_aleph0_of_finite _).le.trans (aleph0_le_mk ι))]
    rw [h3]
    exact h

theorem infinite_and_lt_of_finite {α ι : Type} [Finite ι] {U : Set α} (hU : U.Infinite) :
    U.Infinite ∧ #ι < #U := by
  have := hU.to_subtype
  exact ⟨hU, (lt_aleph0_of_finite ι).trans_le (aleph0_le_mk U)⟩

theorem univ_infinite_and_lt_of_countable {ι : Type} [Countable ι] :
    (Set.univ : Set ℂ).Infinite ∧ #ι < #(Set.univ : Set ℂ) := by
  rw [mk_univ_complex]
  exact ⟨Set.infinite_univ, (mk_le_aleph0_iff.mpr ‹_›).trans_lt aleph0_lt_continuum⟩

end B0153

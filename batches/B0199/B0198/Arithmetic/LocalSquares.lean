module

public import B0198.Arithmetic.NormCharacterDistinction

@[expose] public section

namespace B0198.Arithmetic

open NumberField Finset
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

def localSquares (v : Place K) : Subgroup Kˣ :=
  ⨅ b : Kˣ, localNormSubgroup b {v}

theorem mem_localSquares (x : Kˣ) (v : Place K) :
    x ∈ localSquares v ↔ ¬ nonsplit x v := by
  rw [localSquares, Subgroup.mem_iInf]
  constructor
  · intro hx h
    obtain ⟨b, hb⟩ := exists_local_nonNorm x v h
    exact hb (localNorm_symm _ _ _ (hx b v (mem_singleton_self _)))
  · intro hn b w hw
    rw [mem_singleton.mp hw]
    exact localNorm_of_square_right _ _ _ hn

def localSquaresOn (U : Finset (Place K)) : Subgroup Kˣ :=
  ⨅ v ∈ U, localSquares v

theorem mem_localSquaresOn (x : Kˣ) (U : Finset (Place K)) :
    x ∈ localSquaresOn U ↔ ∀ v ∈ U, ¬ nonsplit x v := by
  simp only [localSquaresOn, Subgroup.mem_iInf, mem_localSquares]

theorem localSquaresOn_ker (S : Finset (PrimeIdeal K)) :
    localSquaresOn (allPlaces S) = (localSquareClasses S).ker := by
  ext x
  rw [mem_localSquaresOn, MonoidHom.mem_ker]
  constructor
  · intro hx
    apply Prod.ext
    · funext p
      change localClass (p.val.adicCompletion K) (QuotientGroup.mk x) = 1
      rw [localClass_mk, squareClass_one_iff]
      exact not_not.mp (hx (.inl p.val) (inl_mem_disjSum.mpr p.property))
    · funext v
      change localClass v.Completion (QuotientGroup.mk x) = 1
      rw [localClass_mk, squareClass_one_iff]
      exact not_not.mp (hx (.inr v) (inr_mem_disjSum.mpr (mem_univ _)))
  · intro hx v hv
    rw [← mem_localSquares, localSquares, Subgroup.mem_iInf]
    intro b w hw
    rw [mem_singleton.mp hw]
    exact localSquareClasses_ker b S hx v hv

theorem localSquaresOn_sup (S : Finset (PrimeIdeal K)) (v : Place K) (hv : v ∈ allPlaces S) :
    localSquaresOn ((allPlaces S).erase v) ⊔ localSquares v = ⊤ := by
  apply top_unique
  intro x _
  · obtain ⟨y, hy⟩ := exists_localSquare_pattern S (fun w => if w = v then x else 1)
    refine Subgroup.mem_sup.mpr ⟨y, ?_, y⁻¹ * x, (mem_localSquares _ _).mpr ?_, by group⟩
    · rw [mem_localSquaresOn]
      intro w hw
      obtain ⟨hne, hm⟩ := mem_erase.mp hw
      have hh := hy w hm
      rw [ite_eq_right hne, mul_one, ← mem_localSquares, Subgroup.inv_mem_iff] at hh
      exact (mem_localSquares _ _).mp hh
    · simpa using hy v hv

end B0198.Arithmetic

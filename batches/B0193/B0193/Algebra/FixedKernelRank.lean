module

public import B0193.Algebra.FixedKernel
import Mathlib.LinearAlgebra.Dimension.Localization

public section

namespace B0193

open LinearMap Module

theorem fixed_kernel_rank : Statements.FixedKernelRank := by
  intro p m hp R M W _ _ _ _ _ _ _ _ _ _ _ _ A h I U hf ht hi
  let Z := PadicInt p
  have : Module.Finite Z (range A) :=
    Module.Finite.of_surjective (A.rangeRestrict.restrictScalars Z) A.surjective_rangeRestrict
  have hl := (cyclotomic_rank p m R (range A) h
    (fun j hj => infinite_cokernel_of_fixed_kernel p A h hf j (hi j hj))).1
  have hm := (cyclotomic_rank p m R M h hi).2 ht
  have he : finrank Z (W ⧸ range A) + finrank Z (range A) = finrank Z W :=
    ((range A).restrictScalars Z).finrank_quotient_add_finrank
  have hk : finrank Z (range A) + finrank Z (ker A) = finrank Z M := by
    have hh := ((ker A).restrictScalars Z).finrank_quotient_add_finrank
    rw [(Submodule.Quotient.restrictScalarsEquiv Z (ker A)).finrank_eq,
      (A.quotKerEquivRange.restrictScalars Z).finrank_eq] at hh
    exact hh
  rw [I.finrank_quotient_add_finrank]
  change p ^ m - 1 ≤ finrank Z (range A) at hl
  change p ^ m ≤ finrank Z M at hm
  change p ^ m + finrank Z (W ⧸ range A) ≤ finrank Z W + min 1 (finrank Z (ker A))
  omega

end B0193

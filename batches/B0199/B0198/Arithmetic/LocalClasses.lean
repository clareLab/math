module

public import B0198.Arithmetic.ResidueField
public import B0198.Arithmetic.LocalPowerClasses

public section

namespace B0198.Arithmetic

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem two_ne_zero_of_algebra (k : Type*) [Field k] [Algebra K k] :
    (↑(2 : ℕ) : k) ≠ 0 := by
  rw [← map_natCast (algebraMap K k)]
  exact (map_ne_zero (algebraMap K k)).mpr (by norm_num)

open scoped Valued in
theorem finite_squareClass_adic (p : PrimeIdeal K) :
    Finite (SquareClass (p.adicCompletion K)) := by
  have := properSpace_adicCompletion p
  exact localPowerClasses (p.adicCompletion K) 2 (two_ne_zero_of_algebra (K := K) _)

theorem finite_squareClass_infinite (v : InfinitePlace K) :
    Finite (SquareClass v.Completion) := by
  have h : 1 < ‖(2 : v.Completion)‖ := by
    have e := (InfinitePlace.Completion.isometry_extensionEmbedding v).dist_eq 2 0
    rw [map_zero, map_ofNat, dist_zero_right, dist_zero_right] at e
    rw [← e]
    norm_num
  let : NontriviallyNormedField v.Completion :=
    { (inferInstance : NormedField v.Completion) with non_trivial := ⟨2, h⟩ }
  exact localPowerClasses v.Completion 2 (two_ne_zero_of_algebra (K := K) _)

theorem finiteLocalClasses : Statements.FiniteLocalClasses := by
  intro K _ _ S
  have hp (p : S) : Finite (SquareClass (p.val.adicCompletion K)) := finite_squareClass_adic p.val
  have hv (v : InfinitePlace K) : Finite (SquareClass v.Completion) := finite_squareClass_infinite v
  unfold LocalClasses
  infer_instance

end B0198.Arithmetic

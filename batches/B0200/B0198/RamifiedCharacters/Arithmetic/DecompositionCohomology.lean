module

public import B0198.RamifiedCharacters.Arithmetic.TameQuotient
public import B0198.RamifiedCharacters.Algebra.TameInflation
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem decomposition_cohomology : Statements.DecompositionCohomology := by
  intro F L _ _ _ _ _ p P odd prime lies D
  obtain ⟨N, normal, cl, ho, zd, x, y, ht, act, it, ip, fac, rel⟩ :=
    tame_quotient F L p P odd prime lies
  let π := QuotientGroup.mk' N
  have cp : Continuous π := continuous_quotient_mk'
  have sp : Function.Surjective π := QuotientGroup.mk'_surjective N
  have ok : oddFiniteQuotients π.ker := by
    unfold π
    rw [QuotientGroup.ker_mk']
    exact ho
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  let q := Nat.card (𝓞 F ⧸ p.asIdeal)
  have oq : Odd q := by
    rw [Ideal.mem_of_liesOver P p.asIdeal, map_ofNat] at odd
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
    apply Nat.not_even_iff_odd.mp
    intro ev
    have e := frobenius_root prime odd y.val q act
      (n := 1) (ζ := -1) (by norm_num)
    rw [map_neg, map_one, ev.neg_one_pow] at e
    norm_num at e
  obtain ⟨n, hn⟩ := oq
  change π y * π x = π x ^ q * π y at rel
  rw [hn] at rel
  obtain ⟨u, v, cu, cv, au, av, ux, uy, vx, vy, rep⟩ :=
    tame_inflation π cp sp ok (π x) (π y) n it ip fac rel
  refine ⟨x, y, u ∘ π, v ∘ π, ht, act, cu.comp_continuous cp, cv.comp_continuous cp,
    ?_, ?_, ux, uy, vx, vy, ?_⟩
  · intro g h
    simp only [Function.comp_apply, map_mul, au]
  · intro g h
    simp only [Function.comp_apply, map_mul, av]
  intro A _ _ ann w cw hw
  exact rep ann w cw hw

end B0198.RamifiedCharacters

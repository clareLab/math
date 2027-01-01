module

public import B0198.RamifiedCharacters.Arithmetic.InertiaAndFrobenius
public import B0198.RamifiedCharacters.Arithmetic.FrobeniusFixingRadicals
public import B0198.RamifiedCharacters.Arithmetic.FrobeniusModuloInertia
public import B0198.RamifiedCharacters.Arithmetic.InertiaOnRadicals
import B0198.Arithmetic.Valuations
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField WithZero
open scoped Pointwise

theorem inertia_radical_quotient : Statements.RadicalQuotient := by
  intro F L _ _ _ _ _ p P odd prime lies u ou r base step D q
  have hr (n : ℕ) : r n ^ (2 ^ n) = algebraMap F L u.val := by
    induction n with
    | zero => simpa using base
    | succ n ih => rw [pow_succ', pow_mul, step, ih]
  obtain ⟨τ, ht, _, per, gen⟩ := inertia_on_radicals F L p P odd prime lies u ou
  have moved : τ (r 1) ≠ r 1 := by
    intro e
    have d := (per 1 _ (hr 1) 1).mp (by rwa [pow_one])
    exact (by decide : ¬ (2 : ℕ) ^ 1 ∣ 1) d
  obtain ⟨φ, act, fix⟩ := frobenius_fixing_radicals F L p P odd prime lies u ou r base step
  have hd : φ ∈ D := (decomposition_by_frobenius F L p P prime lies φ act φ).mpr
    ⟨1, Subgroup.one_mem _, φ, (Subgroup.zpowers φ).le_topologicalClosure
      (Subgroup.mem_zpowers _), (one_mul φ).symm⟩
  let x : D := ⟨τ, Ideal.inertia_le_stabilizer _ ht⟩
  let y : D := ⟨φ, hd⟩
  let N := radicalKernel P u
  let π := QuotientGroup.mk' N
  have : CompactSpace D := isCompact_iff_compactSpace.mp
    (decomposition_closed (F := F) P).isCompact
  have cl : IsClosed (N : Set D) := radicalKernel_closed P u
  have nz : ord p u ≠ 0 := fun h => ou (by rw [h]; exact dvd_zero _)
  have ho : oddFiniteQuotients N := radicalKernel_odd P u p odd prime lies nz
  refine ⟨N, inferInstance, fun _ => Iff.rfl, cl, ho, quotient_zero_dimensional N,
    x, y, ht, moved, act, fix,
    quotient_period N x ?_, quotient_period N y ?_,
    radical_product odd prime lies x y ht act gen r hr fix, ?_⟩
  · intro n
    let U := MulAction.stabilizer Gal(L/F) (r n)
    exact ⟨U.comap D.subtype,
      (stabilizer_isOpen_of_isIntegral (K := F) (r n)).preimage continuous_subtype_val,
      fun g hg => MulAction.mem_stabilizer_iff.mpr (hg.2 n _ (hr n)),
      fun k h => (per n _ (hr n) k).mp (MulAction.mem_stabilizer_iff.mp
        (show τ ^ k ∈ U from h))⟩
  · intro n
    obtain ⟨U, op, sub, test⟩ :=
      (frobenius_modulo_inertia F L p P odd prime lies φ act).2 n
    exact ⟨U.comap D.subtype, op.preimage continuous_subtype_val, fun _ h => sub h.1, test⟩
  change π y * π x = π x ^ q * π y
  rw [← map_mul, ← map_pow, ← map_mul]
  apply QuotientGroup.eq.mpr
  constructor
  · have h : x ∈ P.inertia D := ht
    have e : y⁻¹ * x ^ q * y ∈ P.inertia D := by
      simpa using Subgroup.Normal.conj_mem (x ^ q) ((P.inertia D).pow_mem h q) y⁻¹
    rw [mul_inv_rev, mul_assoc, ← mul_assoc y⁻¹]
    exact (P.inertia D).mul_mem ((P.inertia D).inv_mem h) e
  intro n z hz
  change (φ * τ).symm ((τ ^ q * φ) z) = z
  exact (φ * τ).symm_apply_eq.mpr
    (frobenius_on_radicals F L p P odd prime lies φ q act τ ht u n z hz).symm

end B0198.RamifiedCharacters

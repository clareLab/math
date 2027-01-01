module

public import B0198.RamifiedCharacters.Arithmetic.CyclicKummerComparison
public import B0198.RamifiedCharacters.Arithmetic.DecompositionRoots
public import B0198.RamifiedCharacters.Arithmetic.TamePullback
import Mathlib.FieldTheory.Galois.Profinite

public section

namespace B0198.RamifiedCharacters

open B0198.Arithmetic NumberField
open scoped Pointwise

theorem local_multiplicative_order : Statements.LocalMultiplicativeOrder := by
  intro F L _ _ _ _ _ p P odd prime lies m d hm card D
  have fix := decomposition_roots odd prime lies card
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
  rw [card] at act rel
  refine ⟨fix, x, y, ht, act, ?_⟩
  intro k Q _ hk ρ cρ dx w hw ζ hz r
  have hζ : ζ ^ (2 ^ m : ℕ) = 1 :=
    Units.ext ((Units.val_pow_eq_pow_val _ _).trans hz.pow_eq_one)
  let t (a b : Q) := r • w a b
  have ht' (a b c : Q) : t a b + t (a * b) c = t b c + t a (b * c) := by
    unfold t
    rw [← smul_add, hw, smul_add]
  have h := (cyclic_kummer_comparison D (2 ^ m) ζ hz (fix ζ hζ)
    (fun g h => t (ρ g) (ρ h))).trans
      (tame_pullback π cp sp ok x y m d hm it ip fac rel k hk ρ cρ dx t ht')
  simpa only [t, root_smul hz, smul_sub] using h

end B0198.RamifiedCharacters

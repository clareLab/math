module

public import B0198.Cohomology.Support
public import B0198.Cohomology.Relative
import Mathlib.Tactic.NormNum

public section

namespace B0198.Cohomology

noncomputable def half : Circle := ((1 / 2 : ℚ) : Circle)

theorem half_add : half + half = 0 := by
  unfold half
  rw [← AddCircle.coe_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num]
  exact AddCircle.coe_period _

theorem half_ne : half ≠ 0 := by
  have h : (1 / 2 : ℚ) ∈ Set.Ico (0 : ℚ) 1 := by constructor <;> norm_num
  have : Fact (0 < (1 : ℚ)) := ⟨by norm_num⟩
  exact mt (AddCircle.coe_eq_zero_iff_of_mem_Ico h).mp (by norm_num)

theorem half_parity (n : ℕ) : n • half = 0 ↔ Even n := by
  have e : ∀ m : ℕ, (m + m) • half = 0 := by
    intro m
    rw [add_smul, ← smul_add, half_add, smul_zero]
  constructor
  · intro hn
    rcases Nat.even_or_odd n with h | ⟨k, rfl⟩
    · exact h
    · rw [two_mul, add_smul, e, zero_add, one_smul] at hn
      exact (half_ne hn).elim
  · rintro ⟨m, rfl⟩
    exact e m

variable {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
  {r : ∀ v, Localization X (Y v)} {S : Set V} {z w : relativeCycles r}

open scoped Classical in
noncomputable def localHalf (z : relativeCycles r) (v : V) : Circle :=
  if v ∈ localSupport z then half else 0

theorem localHalf_support (z : relativeCycles r) :
    Function.support (localHalf z) ⊆ localSupport z := by
  intro v hv
  by_contra hn
  exact hv (ite_eq_right hn)

theorem halfCount_eq (hz : Supported S z) : halfCount z = (localSupport z).ncard • half := by
  classical
  change ∑ᶠ v, localHalf z v = _
  rw [Set.ncard_eq_toFinset_card _ hz.2.1, finsum_eq_sum_of_support_subset _
    ((localHalf_support z).trans hz.2.1.coe_toFinset.ge)]
  exact (Finset.sum_congr rfl fun v hv => show localHalf z v = half from
    ite_eq_left (hz.2.1.mem_toFinset.mp hv)).trans (Finset.sum_const _)

theorem halfCount_add (hu : ∀ v ∈ S, UniqueTwoTorsion (Y v))
    (hz : Supported S z) (hw : Supported S w) : halfCount (z + w) = halfCount z + halfCount w := by
  classical
  have ez := hz.2.1.subset (localHalf_support z)
  have ew := hw.2.1.subset (localHalf_support w)
  change ∑ᶠ v, localHalf (z + w) v = (∑ᶠ v, localHalf z v) + ∑ᶠ v, localHalf w v
  rw [← finsum_add_distrib ez ew]
  apply congrArg finsum
  funext v
  by_cases a : v ∈ localSupport z <;> by_cases b : v ∈ localSupport w <;>
    simp [localHalf, support_add_iff hu hz hw, a, b, half_add]

noncomputable def supportCharacter (r : ∀ v, Localization X (Y v)) (S : Set V)
    (hu : ∀ v ∈ S, UniqueTwoTorsion (Y v)) : supportedSubgroup r S →+ Circle where
  toFun z := halfCount z.val
  map_zero' := by
    have e : localSupport (0 : relativeCycles r) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => h boundary_zero
    change halfCount (0 : relativeCycles r) = 0
    rw [halfCount_eq (show Supported S (0 : relativeCycles r) from
      (supportedSubgroup r S).zero_mem), e, Set.ncard_empty, zero_smul]
  map_add' z w := halfCount_add hu z.property w.property

end B0198.Cohomology

namespace B0198.Cohomology

theorem supportCharacter_apply {V : Type} {X : DiscreteModule} {Y : V → DiscreteModule}
    (r : ∀ v, Localization X (Y v)) (S : Set V) (hu : ∀ v ∈ S, UniqueTwoTorsion (Y v))
    (z : supportedSubgroup r S) : supportCharacter r S hu z = halfCount z.val := by
  rfl

end B0198.Cohomology

module

public import B0191.Hyperlinear.FamilyAverages

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups SoficGroups.KunThomInvariantOrthogonal

variable {ι : Type} [Fintype ι] {d : ℕ}

theorem family_displacement_sq (U : UnitaryMatrix d) (p : ι → ComplexMatrix d) :
    ‖familyConjugation U (familyVector p) - familyVector p‖ ^ 2 =
      ∑ i, ‖matrixVector (U.val * p i - p i * U.val)‖ ^ 2 := by
  rw [familyConjugation_apply, ← map_sub, familyVector_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← matrixVector_mul_right_norm U, Pi.sub_apply, conjugateFamily, sub_mul, mul_assoc,
    show (U⁻¹).val * U.val = 1 from U.property.1, mul_one]

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G) (S : Finset G)
  (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)

include hs hq in
theorem eventually_family_displacement {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (U.size n)), IsOrthogonalFamily p →
      let y := orbitAverage S (U.familyOrbit n p) m 1
      (∃ g ∈ S, ‖familyConjugation (U.unitary n g) (familyVector p) - familyVector p‖ ≤ 2 ∧
        Q.kazhdanConstant * ‖familyVector p - y‖ ≤
        ‖familyConjugation (U.unitary n g) (familyVector p) - familyVector p‖ + δ) ∧
      ∀ a ∈ S, Q.kazhdanConstant * ‖familyConjugation (U.unitary n a) y - y‖ ≤ δ := by
  let r := kazhdanMarkovContractionFactor Q S
  let ε := δ / (2 * (Q.kazhdanConstant + 1))
  have hk := Q.positive
  have hp : 0 < ε := by unfold ε; positivity
  have hε : 2 * (Q.kazhdanConstant + 1) * ε = δ := mul_div_cancel₀ _ (by positivity)
  have he : ε ≤ δ / 2 := by nlinarith
  have hr : 0 ≤ r := kazhdanMarkovContractionFactor_nonneg Q S
  have hr' : r < 1 := kazhdanMarkovContractionFactor_lt_one Q S ⟨1, hs⟩
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually_lt_const
    (show 0 < δ / 8 by positivity)).exists
  have ht := (eventually_all_finset S).mpr fun a _ => U.eventually_family_action S hs a 1 hp m
  refine ⟨m, ?_⟩
  filter_upwards [U.uniform_family_bound S hs Q hq hp m, ht] with n hn hu
  intro ι _ p h
  let v := U.familyOrbit n p
  let y := orbitAverage S v m 1
  obtain ⟨g, hg, hb⟩ := hn ι p h
  have hi : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have h₀ : v 1 = familyVector p := by simp [v, familyOrbit, U.identity, conjugateFamily_one]
  have h₁ : v g = familyConjugation (U.unitary n g) (familyVector p) :=
    (familyConjugation_apply _ _).symm
  have hD : ‖v g - v 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact add_le_add (U.familyOrbit_norm n h _) (U.familyOrbit_norm n h _)
  constructor
  · refine ⟨g, hg, ?_, ?_⟩
    · rw [h₀, h₁] at hD
      exact hD
    have hh : Q.kazhdanConstant * ‖v 1 - y‖ ≤ (1 + r ^ m) * ‖v g - v 1‖ + ε := by
      have hh := hb 0 (Finset.mem_range.mpr (Nat.succ_pos _)) m hi 1 hs 1 hs
      rw [pow_zero] at hh
      exact hh.le
    rw [h₀, h₁] at hh hD
    linarith only [hh, he, hm, hδ, mul_le_mul_of_nonneg_left hD (pow_nonneg hr m)]
  · intro a ha
    let z := orbitAverage S v m a
    let w := familyConjugation (U.unitary n a) y
    have h₁ : ‖w - z‖ ≤ ε := by
      rw [norm_sub_rev]
      simpa only [mul_one] using hu a ha ι p h
    have h₂ : Q.kazhdanConstant * ‖z - y‖ ≤
        (r ^ m + r ^ m) * ‖v g - v 1‖ + ε := (hb m hi m hi a ha 1 hs).le
    have h₃ : ‖v g - v 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [show (2 : ℝ) = 1 + 1 by norm_num]
      exact add_le_add (U.familyOrbit_norm n h _) (U.familyOrbit_norm n h _)
    change Q.kazhdanConstant * ‖w - y‖ ≤ δ
    linarith only [mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub w z y) hk.le,
      mul_le_mul_of_nonneg_left h₁ hk.le, h₂, hε, hm,
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hr m)]

end UnitaryModel

end

end B0191

module

public import B0191.Hyperlinear.KrausFamily

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology SoficGroups SoficGroups.KunThomInvariantOrthogonal

structure KrausFamily (d : ℕ) where
  index : Type
  finite : Fintype index
  matrices : index → ComplexMatrix d
  contractive : IsContractiveFamily matrices

attribute [instance] KrausFamily.finite

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G) (S : Finset G)

variable (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)

include hs hq in
theorem uniform_kraus_bound {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (U.size n)), IsContractiveFamily p →
      ∃ g ∈ S, AverageBound Q S (U.familyOrbit n p) ε (m + 1) S g := by
  classical
  let R (n : ℕ) (P : KrausFamily (U.size n)) :=
    ∃ g ∈ S, AverageBound Q S (U.familyOrbit n P.matrices) ε (m + 1) S g
  have aux (n) : ∃ P : KrausFamily (U.size n), R n P → ∀ T, R n T := by
    by_cases h : ∀ T, R n T
    · have he (f : Empty → ComplexMatrix (U.size n)) (A : ComplexMatrix (U.size n)) :
          ‖familyVector f‖ ≤ ‖matrixVector A‖ := by
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), familyVector_sq]
        simp
      exact ⟨⟨Empty, inferInstance, Empty.elim, ⟨fun A => he _ A, fun A => he _ A⟩⟩,
        fun _ => h⟩
    push Not at h
    obtain ⟨P, hp⟩ := h
    exact ⟨P, fun h => (hp h).elim⟩
  choose P hP using aux
  obtain ⟨g, hg, he⟩ := eventually_average_bound Q S hs hq
    (fun n => U.familyOrbit n (P n).matrices) (fun _ => 1)
    (fun n => U.contractive_orbit_norm n (P n).contractive)
    (U.contractive_gram fun n => (P n).contractive) hε (m + 1) S
  filter_upwards [he] with n hn
  intro ι _ p hp
  exact hP n ⟨g, hg, hn⟩ ⟨ι, inferInstance, p, hp⟩

include hs in
theorem eventually_kraus_action (a g : G) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (U.size n)), IsContractiveFamily p →
      ‖orbitAverage S (U.familyOrbit n p) m (a * g) -
        familyConjugation (U.unitary n a) (orbitAverage S (U.familyOrbit n p) m g)‖ ≤ ε := by
  induction m generalizing g with
  | zero =>
    have hh := (U.multiplicative a g).const_mul 2
    rw [mul_zero] at hh
    filter_upwards [hh.eventually_lt_const hε] with n hn
    intro ι _ p hp
    exact (U.contractive_action_error a g n hp).trans hn.le
  | succ m ih =>
    have he := (eventually_all_finset S).mpr fun s _ => ih (g * s)
    filter_upwards [he] with n hn
    intro ι _ p hp
    have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
    rw [orbitAverage, orbitAverage, map_smul, map_sum, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ hc]
    refine (norm_sum_le _ _).trans ?_
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
      Finset.sum_le_sum (s := S) (fun s h => hn s h ι p hp)

include hs hq in
theorem eventually_kraus_displacement {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (U.size n)), IsContractiveFamily p →
      let y := orbitAverage S (U.familyOrbit n p) m 1
      (∃ g ∈ S, Q.kazhdanConstant * ‖familyVector p - y‖ ≤
        2 * ‖familyConjugation (U.unitary n g) (familyVector p) - familyVector p‖ + δ) ∧
      ∀ a ∈ S, Q.kazhdanConstant * ‖familyConjugation (U.unitary n a) y - y‖ ≤ δ := by
  let r := kazhdanMarkovContractionFactor Q S
  let ε := δ / (2 * (Q.kazhdanConstant + 1))
  have hk := Q.positive
  have hp : 0 < ε := by unfold ε; positivity
  have hε : 2 * (Q.kazhdanConstant + 1) * ε = δ := mul_div_cancel₀ _ (by positivity)
  have he : ε ≤ δ := by nlinarith
  have hr : 0 ≤ r := kazhdanMarkovContractionFactor_nonneg Q S
  have hr' : r < 1 := kazhdanMarkovContractionFactor_lt_one Q S ⟨1, hs⟩
  obtain ⟨m, hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').eventually_lt_const
    (show 0 < δ / 8 by positivity)).exists
  have ht := (eventually_all_finset S).mpr fun a _ => U.eventually_kraus_action S hs a 1 hp m
  refine ⟨m, ?_⟩
  filter_upwards [U.uniform_kraus_bound S hs Q hq hp m, ht] with n hn hu
  intro ι _ p h
  let v := U.familyOrbit n p
  let y := orbitAverage S v m 1
  obtain ⟨g, hg, hb⟩ := hn ι p h
  have hi : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have h₀ : v 1 = familyVector p := by simp [v, familyOrbit, U.identity, conjugateFamily_one]
  have h₁ : v g = familyConjugation (U.unitary n g) (familyVector p) :=
    (familyConjugation_apply _ _).symm
  constructor
  · refine ⟨g, hg, ?_⟩
    have hh : Q.kazhdanConstant * ‖v 1 - y‖ ≤ (1 + r ^ m) * ‖v g - v 1‖ + ε := by
      have hh := hb 0 (Finset.mem_range.mpr (Nat.succ_pos _)) m hi 1 hs 1 hs
      rw [pow_zero] at hh
      exact hh.le
    rw [h₀, h₁] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right
      (by linarith [show r ^ m ≤ 1 from pow_le_one₀ hr hr'.le] : 1 + r ^ m ≤ 2)
      (norm_nonneg _)) he)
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
      exact add_le_add (U.contractive_orbit_norm n h _) (U.contractive_orbit_norm n h _)
    change Q.kazhdanConstant * ‖w - y‖ ≤ δ
    linarith only [mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub w z y) hk.le,
      mul_le_mul_of_nonneg_left h₁ hk.le, h₂, hε, hm,
      mul_le_mul_of_nonneg_left h₃ (pow_nonneg hr m)]

end UnitaryModel

end

end B0191

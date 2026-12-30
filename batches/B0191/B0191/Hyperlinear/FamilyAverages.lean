module

public import B0191.Hyperlinear.FamilyOrbits
public import B0191.Hyperlinear.ConjugationMeans

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups SoficGroups.KunThomInvariantOrthogonal

structure ProjectionFamily (d : ℕ) where
  index : Type
  finite : Fintype index
  projections : index → ComplexMatrix d
  orthogonal : IsOrthogonalFamily projections

attribute [instance] ProjectionFamily.finite

namespace UnitaryModel

variable {G : Type} [Group G] (U : UnitaryModel G) (S : Finset G)

theorem familyOrbit_average (n : ℕ) {ι : Type} [Fintype ι]
    (p : ι → ComplexMatrix (U.size n)) (m : ℕ) (g : G) :
    orbitAverage S (U.familyOrbit n p) m g =
      familyVector (fun i => conjugationMean S (U.unitary n) m g (p i)) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [orbitAverage]
    simp only [ih, ← map_sum, ← map_smul]
    apply congrArg familyVector
    funext i
    rw [Pi.smul_apply, Finset.sum_apply, conjugationMean_succ]

variable (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)

include hs hq in
theorem uniform_family_bound {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (U.size n)), IsOrthogonalFamily p →
      ∃ g ∈ S, AverageBound Q S (U.familyOrbit n p) ε (m + 1) S g := by
  classical
  let R (n : ℕ) (P : ProjectionFamily (U.size n)) :=
    ∃ g ∈ S, AverageBound Q S (U.familyOrbit n P.projections) ε (m + 1) S g
  have aux (n) : ∃ P : ProjectionFamily (U.size n), R n P → ∀ T, R n T := by
    by_cases h : ∀ T, R n T
    · exact ⟨⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim,
        fun i => i.elim⟩, fun _ => h⟩
    push Not at h
    obtain ⟨P, hp⟩ := h
    exact ⟨P, fun h => (hp h).elim⟩
  choose P hP using aux
  obtain ⟨g, hg, he⟩ := eventually_average_bound Q S hs hq
    (fun n => U.familyOrbit n (P n).projections) (fun _ => 1)
    (fun n => U.familyOrbit_norm n (P n).orthogonal)
    (U.family_gram fun n => (P n).orthogonal) hε (m + 1) S
  filter_upwards [he] with n hn
  intro ι _ p hp
  exact hP n ⟨g, hg, hn⟩ ⟨ι, inferInstance, p, hp⟩

include hs in
theorem eventually_family_action (a g : G) {ε : ℝ} (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (U.size n)), IsOrthogonalFamily p →
      ‖orbitAverage S (U.familyOrbit n p) m (a * g) -
        familyConjugation (U.unitary n a) (orbitAverage S (U.familyOrbit n p) m g)‖ ≤ ε := by
  induction m generalizing g with
  | zero =>
    have hh := (U.multiplicative a g).const_mul 2
    rw [mul_zero] at hh
    filter_upwards [hh.eventually_lt_const hε] with n hn
    intro ι _ p hp
    exact (U.family_action_error a g n hp).trans hn.le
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

end UnitaryModel

end

end B0191

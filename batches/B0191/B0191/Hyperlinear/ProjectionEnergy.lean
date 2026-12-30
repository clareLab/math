module

public import B0191.Hyperlinear.FamilyDisplacement

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups

variable {ι G : Type} [Fintype ι] {d : ℕ}

def commutatorEnergy (S : Finset G) (U : G → UnitaryMatrix d) (x : ComplexMatrix d) : ℝ :=
  (∑ g ∈ S, ‖matrixVector ((U g).val * x - x * (U g).val)‖ ^ 2) / (4 * S.card)

theorem commutatorEnergy_nonneg (S : Finset G) (U : G → UnitaryMatrix d)
    (x : ComplexMatrix d) : 0 ≤ commutatorEnergy S U x := by
  unfold commutatorEnergy
  positivity

theorem sum_commutatorEnergy (S : Finset G) (U : G → UnitaryMatrix d)
    (p : ι → ComplexMatrix d) :
    ∑ i, commutatorEnergy S U (p i) =
      (∑ g ∈ S, ‖familyConjugation (U g) (familyVector p) - familyVector p‖ ^ 2) /
        (4 * S.card) := by
  simp only [commutatorEnergy, family_displacement_sq, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem family_energy_bounds (S : Finset G) (hs : S.Nonempty) (U : G → UnitaryMatrix d)
    (p y : ι → ComplexMatrix d) {K δ : ℝ} (hk : 0 < K) (hδ : 0 < δ)
    (hd : ∃ g ∈ S, ‖familyConjugation (U g) (familyVector p) - familyVector p‖ ≤ 2 ∧
      K * ‖familyVector p - familyVector y‖ ≤
      ‖familyConjugation (U g) (familyVector p) - familyVector p‖ + δ)
    (hy : ∀ a ∈ S, K * ‖familyConjugation (U a) (familyVector y) - familyVector y‖ ≤ δ) :
    (K ^ 2 / (4 * S.card)) * (∑ i, ‖matrixVector (p i - y i)‖ ^ 2) ≤
      (∑ i, commutatorEnergy S U (p i)) + (4 * δ + δ ^ 2) / (4 * S.card) ∧
    (∑ i, commutatorEnergy S U (y i)) ≤ δ ^ 2 / (4 * K ^ 2) := by
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
  rw [sum_commutatorEnergy, sum_commutatorEnergy]
  constructor
  · obtain ⟨g, hg, hD, h⟩ := hd
    let D (a : G) := ‖familyConjugation (U a) (familyVector p) - familyVector p‖
    have hu := pow_le_pow_left₀ (mul_nonneg hk.le (norm_nonneg _)) h 2
    rw [mul_pow, ← map_sub, familyVector_sq] at hu
    change K ^ 2 * (∑ i, ‖matrixVector (p i - y i)‖ ^ 2) ≤ (D g + δ) ^ 2 at hu
    have ht : D g ^ 2 ≤ ∑ a ∈ S, D a ^ 2 :=
      Finset.single_le_sum (f := fun a => D a ^ 2) (fun _ _ => sq_nonneg _) hg
    change _ ≤ (∑ a ∈ S, D a ^ 2) / (4 * S.card) + _
    field_simp
    linarith only [hu, ht, mul_le_mul_of_nonneg_right hD hδ.le]
  · let D (a : G) := ‖familyConjugation (U a) (familyVector y) - familyVector y‖
    have ha (a : G) (ha : a ∈ S) : K ^ 2 * D a ^ 2 ≤ δ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hk.le (norm_nonneg _)) (hy a ha) _
    have hb := Finset.sum_le_sum (s := S) ha
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hb
    change (∑ a ∈ S, D a ^ 2) / (4 * S.card) ≤ _
    field_simp
    linarith

namespace UnitaryModel

variable [Group G] (U : UnitaryModel G) (S : Finset G)
  (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)

include hs hq in
theorem eventually_projection_energy {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (U.size n)), IsOrthogonalFamily p →
      let Φ := conjugationMean S (U.unitary n) m 1
      let E := commutatorEnergy S (U.unitary n)
      let K := Q.kazhdanConstant
      (K ^ 2 / (4 * S.card)) * (∑ i, ‖matrixVector (p i - Φ (p i))‖ ^ 2) ≤
        (∑ i, E (p i)) + (4 * δ + δ ^ 2) / (4 * S.card) ∧
      (∑ i, E (Φ (p i))) ≤ δ ^ 2 / (4 * K ^ 2) := by
  obtain ⟨m, hm⟩ := U.eventually_family_displacement S hs Q hq hδ
  refine ⟨m, ?_⟩
  filter_upwards [hm] with n hn
  intro ι _ p hp
  have hh := hn ι p hp
  rw [U.familyOrbit_average] at hh
  exact family_energy_bounds S ⟨1, hs⟩ _ p (fun i => conjugationMean S (U.unitary n) m 1 (p i))
    Q.positive hδ hh.1 hh.2

end UnitaryModel

end

end B0191

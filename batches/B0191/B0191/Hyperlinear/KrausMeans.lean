module

public import B0191.Hyperlinear.KrausAverages
public import B0191.Hyperlinear.ApproximateAverages

@[expose] public section

namespace B0191

noncomputable section

open scoped ComplexOrder

open Filter Topology SoficGroups

variable {ι : Type} [Fintype ι] {d : ℕ} {G : Type} [Group G]

theorem IsContractiveFamily.conjugate {X : ι → ComplexMatrix d}
    (h : IsContractiveFamily X) (u : UnitaryMatrix d) :
    IsContractiveFamily (conjugateFamily u X) := by
  constructor
  · intro A
    have he : (fun i => A * conjugateFamily u X i) =
        (fun i => (A * u.val) * X i * (u⁻¹).val) := by
      funext i
      simp only [conjugateFamily, mul_assoc]
    rw [he, familyVector_mul_right u⁻¹ (fun i => (A * u.val) * X i)]
    exact (h.1 _).trans (matrixVector_mul_right_norm u A).le
  · intro A
    have he : (fun i => conjugateFamily u X i * A) =
        (fun i => u.val * (X i * ((u⁻¹).val * A))) := by
      funext i
      simp only [conjugateFamily, mul_assoc]
    rw [he, familyVector_mul_left u (fun i => X i * ((u⁻¹).val * A))]
    exact (h.2 _).trans (matrixVector_mul_left_norm u⁻¹ A).le

theorem familyVector_average_le {S : Finset G} (hs : 1 ∈ S)
    (Y : G → ι → ComplexMatrix d) {b : ℝ} (h : ∀ g ∈ S, ‖familyVector (Y g)‖ ≤ b) :
    ‖familyVector (fun i => (S.card : ℂ)⁻¹ • ∑ g ∈ S, Y g i)‖ ≤ b := by
  have he : (fun i => (S.card : ℂ)⁻¹ • ∑ g ∈ S, Y g i) = (S.card : ℂ)⁻¹ • ∑ g ∈ S, Y g := by
    funext i
    rw [Pi.smul_apply, Finset.sum_apply]
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  rw [he, map_smul, map_sum, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem IsContractiveFamily.mean {X : ι → ComplexMatrix d}
    (h : IsContractiveFamily X) {S : Finset G} (hs : 1 ∈ S) (U : G → UnitaryMatrix d)
    (m : ℕ) (g : G) : IsContractiveFamily (fun i => conjugationMean S U m g (X i)) := by
  induction m generalizing g with
  | zero => exact h.conjugate (U g)
  | succ m ih =>
    constructor
    · intro A
      simp only [conjugationMean_succ, mul_smul_comm, Finset.mul_sum]
      exact familyVector_average_le hs
        (fun s i => A * conjugationMean S U m (g * s) (X i))
        (fun s _ => (ih (g * s)).1 A)
    · intro A
      simp only [conjugationMean_succ, smul_mul_assoc, Finset.sum_mul]
      exact familyVector_average_le hs
        (fun s i => conjugationMean S U m (g * s) (X i) * A)
        (fun s _ => (ih (g * s)).2 A)

namespace UnitaryModel

variable (U : UnitaryModel G) (S : Finset G) (hs : 1 ∈ S)
  (Q : KazhdanPair.{0,0} G) (hq : Q.generators ⊆ S)

def HasFamilyApproximation (δ : ℝ) (n : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (X : I → ComplexMatrix (U.size n)), IsContractiveFamily X →
    ∃ Y : I → ComplexMatrix (U.size n), IsContractiveFamily Y ∧
      (∃ g ∈ S, Q.kazhdanConstant * ‖familyVector X - familyVector Y‖ ≤
        2 * ‖familyConjugation (U.unitary n g) (familyVector X) - familyVector X‖ + δ) ∧
      ∀ a ∈ S, Q.kazhdanConstant *
        ‖familyConjugation (U.unitary n a) (familyVector Y) - familyVector Y‖ ≤ δ

include hs hq in
theorem exists_family_approximation :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ Tendsto δ (hyperfilter ℕ) (𝓝 0) ∧
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), U.HasFamilyApproximation S Q (δ n) n := by
  let ε (l : ℕ) := 1 / (2 : ℝ) ^ l
  have h (l : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), U.HasFamilyApproximation S Q (ε l) n := by
    obtain ⟨m, hm⟩ := U.eventually_kraus_displacement S hs Q hq
      (show 0 < ε l by unfold ε; positivity)
    filter_upwards [hm] with n hn
    intro I _ X hx
    refine ⟨_, hx.mean hs (U.unitary n) m 1, ?_⟩
    have ht := hn I X hx
    dsimp only at ht
    rw [U.familyOrbit_average] at ht
    exact ht
  obtain ⟨l, hl, hh⟩ := exists_diagonal_exponent _ h
  have he : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact ⟨ε ∘ l, fun n => by simp only [Function.comp_apply, ε]; positivity, he.comp hl, hh⟩

end UnitaryModel

end

end B0191

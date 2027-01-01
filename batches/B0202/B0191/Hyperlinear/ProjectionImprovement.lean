module

public import B0191.Hyperlinear.CutEnergy
public import B0191.Hyperlinear.KazhdanGenerators

@[expose] public section

namespace B0191

noncomputable section

open Filter Topology SoficGroups
open scoped ComplexOrder

variable {G : Type} {d : ℕ}

def HasProjectionImprovement (S : Finset G) (U : G → UnitaryMatrix d) (κ α ε : ℝ) : Prop :=
  let E := commutatorEnergy S U
  ∃ r : ComplexMatrix d, star r = r ∧ r * r = r ∧ ‖matrixVector (1 - r)‖ ^ 2 ≤ ε ∧
    ∀ p : ComplexMatrix d, star p = p → p * p = p → r * p = p →
      E p ≤ κ / 64 * ‖matrixVector p‖ ^ 2 →
      ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧
        κ * ‖matrixVector (f - p)‖ ^ 2 ≤ 18 * E p ∧
        23 / 32 * ‖matrixVector p‖ ^ 2 ≤ ‖matrixVector f‖ ^ 2 ∧
        ‖matrixVector f‖ ^ 2 ≤ 41 / 32 * ‖matrixVector p‖ ^ 2 ∧
        E f ≤ α * ‖matrixVector p‖ ^ 2

def HasUniformImprovement (S : Finset G) (U : G → UnitaryMatrix d) (κ α ε η : ℝ) : Prop :=
  let E := commutatorEnergy S U
  ∃ r : ComplexMatrix d, star r = r ∧ r * r = r ∧ ‖matrixVector (1 - r)‖ ^ 2 ≤ ε ∧
    ∀ p : ComplexMatrix d, star p = p → p * p = p → r * p = p →
      ∃ f : ComplexMatrix d, star f = f ∧ f * f = f ∧
        |‖matrixVector f‖ ^ 2 - ‖matrixVector p‖ ^ 2| ≤ ‖matrixVector (f - p)‖ ^ 2 ∧
        κ * ‖matrixVector (f - p)‖ ^ 2 ≤ (9 + η) * E p ∧ E f ≤ α * ‖matrixVector p‖ ^ 2

theorem uniformImprovement_of_bounds (S : Finset G) (U : G → UnitaryMatrix d)
    (Φ : ComplexMatrix d →ₗ[ℂ] ComplexMatrix d)
    (hΦ : ∀ p, star p = p → p * p = p → (Φ p).PosSemidef ∧ (Φ p).trace = p.trace)
    {κ α b c ε η : ℝ} (hk : 0 < κ) (hα : 0 < α) (hη : 0 < η)
    (hε : b / (α * η / 9) + c / (α ^ 2 / 36) ≤ ε)
    (h : ∀ (ι : Type) [Fintype ι] (p : ι → ComplexMatrix d), IsOrthogonalFamily p →
      κ * (∑ i, ‖matrixVector (p i - Φ (p i))‖ ^ 2) ≤ (∑ i, commutatorEnergy S U (p i)) + b ∧
      (∑ i, commutatorEnergy S U (Φ (p i))) ≤ c) :
    HasUniformImprovement S U κ α ε η := by
  let E := commutatorEnergy S U
  let F (p) := κ * ‖matrixVector (p - Φ p)‖ ^ 2 - E p
  have he : E 0 = 0 := by simp [E, commutatorEnergy, matrixVector_norm_sq]
  have hf : F 0 = 0 := by simp [F, he, matrixVector_norm_sq]
  have H (ι : Type) [Fintype ι] (p : ι → ComplexMatrix d) (hp : IsOrthogonalFamily p) :
      (∑ i, F (p i)) ≤ b ∧ (∑ i, E (Φ (p i))) ≤ c := by
    refine ⟨?_, (h ι p hp).2⟩
    unfold F
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_le_iff_le_add, add_comm b]
    exact (h ι p hp).1
  obtain ⟨r, hr, hr', hb, hh⟩ := exists_joint_projection_bound F (fun p => E (Φ p))
    (by positivity : 0 < α * η / 9) (by positivity : 0 < α ^ 2 / 36) hf (by rw [map_zero, he]) H
  refine ⟨r, hr, hr', hb.trans hε, ?_⟩
  intro p hp hp' hrp
  by_cases hg : E p ≤ α * ‖matrixVector p‖ ^ 2
  · refine ⟨p, hp, hp', ?_, ?_, hg⟩
    · simp
    · rw [matrixVector_sub, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact mul_nonneg (by positivity) (commutatorEnergy_nonneg _ _ _)
  obtain ⟨hd, ht⟩ := hh p hp hp' hrp
  obtain ⟨hz, hz'⟩ := hΦ p hp hp'
  obtain ⟨f, hf, hf', hdist, henergy⟩ := exists_cut_energy S U hz hz' hp hp' hα ht
  have h₁ : κ * ‖matrixVector (f - p)‖ ^ 2 ≤ (9 + η) * E p := by
    unfold F at hd
    linarith only [mul_le_mul_of_nonneg_left hdist hk.le, hd,
      mul_le_mul_of_nonneg_left (not_le.mp hg).le hη.le]
  have h₃ := projection_sq_sub_le hp hp' hf hf'
  rw [matrixVector_sub, norm_sub_rev, ← matrixVector_sub] at h₃
  exact ⟨f, hf, hf', abs_le.mpr ⟨by linarith only [h₃], projection_sq_sub_le hf hf' hp hp'⟩,
    h₁, henergy⟩

theorem HasUniformImprovement.restrict {S : Finset G} {U : G → UnitaryMatrix d}
    {κ α ε : ℝ} (h : HasUniformImprovement S U κ α ε 9) (hk : 0 < κ) :
    HasProjectionImprovement S U κ α ε := by
  obtain ⟨r, hr, hr', hb, hh⟩ := h
  refine ⟨r, hr, hr', hb, ?_⟩
  intro p hp hp' hrp hlo
  obtain ⟨f, hf, hf', _, hu, henergy⟩ := hh p hp hp' hrp
  let E := commutatorEnergy S U
  have h₁ : κ * ‖matrixVector (f - p)‖ ^ 2 ≤ 18 * E p := by
    rw [show (18 : ℝ) = 9 + 9 by norm_num]
    exact hu
  have h₂ : ‖matrixVector (f - p)‖ ^ 2 ≤ 9 / 32 * ‖matrixVector p‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ hk
    change E p ≤ _ at hlo
    linarith only [h₁, hlo]
  have h₃ := projection_sq_sub_le hp hp' hf hf'
  rw [matrixVector_sub, norm_sub_rev, ← matrixVector_sub] at h₃
  exact ⟨f, hf, hf', h₁, by linarith only [h₂, h₃],
    by linarith only [h₂, projection_sq_sub_le hf hf' hp hp'], henergy⟩

namespace UnitaryModel

variable [Group G] (U : UnitaryModel G)

theorem eventually_uniform (S : Finset G) (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G)
    (hq : Q.generators ⊆ S) {α ε η : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hη : 0 < η) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), HasUniformImprovement S (U.unitary n)
      (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε η := by
  have hk := Q.positive
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  let f (δ : ℝ) := (4 * δ + δ ^ 2) / (4 * S.card) / (α * η / 9) +
    δ ^ 2 / (4 * Q.kazhdanConstant ^ 2) / (α ^ 2 / 36)
  have ht : Continuous f := by unfold f; fun_prop
  have h₀ : f 0 < ε := by simpa [f]
  have ht' : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := ht.continuousWithinAt
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hd, he⟩ := (hz.and (ht'.eventually_lt_const h₀)).exists
  obtain ⟨m, hm⟩ := U.eventually_projection_energy S hs Q hq hd
  filter_upwards [hm] with n hn
  refine uniformImprovement_of_bounds S _ (conjugationMean S (U.unitary n) m 1)
    (fun p hp hp' => ?_) (by positivity) hα hη he.le hn
  have H := conjugationMean_projection S (U.unitary n) ⟨1, hs⟩ m 1 hp hp'
  exact ⟨H.1, H.2.2⟩

theorem eventually_improve (S : Finset G) (hs : 1 ∈ S) (Q : KazhdanPair.{0,0} G)
    (hq : Q.generators ⊆ S) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), HasProjectionImprovement S (U.unitary n)
      (Q.kazhdanConstant ^ 2 / (4 * S.card)) α ε := by
  have hk := Q.positive
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨1, hs⟩
  filter_upwards [U.eventually_uniform S hs Q hq hα hε (by norm_num : (0 : ℝ) < 9)]
    with n hn
  exact hn.restrict (by positivity)

end UnitaryModel

end

end B0191

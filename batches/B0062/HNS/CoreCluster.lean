module

public import HNS.ClusterSystem

/-!
# The cluster group of a core with local relations

`exists_radius_clusterSystem` packages the previous files: there is a radius `r`
such that every expanding system with `r`-local relations off a small set has,
for a base tolerance `T₀` in the admissible range,

* the improvement property at the scales `2^i T₀`, `i ≤ k`;
* a cluster system `X` at the top tolerance `2^k T₀`;
* for every permutation of defect at most `2^k T₀`, a nearby one of defect at
  most `T₀` (so every class of `X` has a representative of defect at most `T₀`).
-/

@[expose] public section

namespace HNS

open Finset

/-- The constant of the improvement theorem's admissible range. -/
noncomputable def rangeConst {G : Type} [Group G] (P : SoficGroups.KazhdanPair.{0, 0} G)
    (S : Finset G) (h : ℝ) : ℝ :=
  5 * (4 + h * (216 / ((S.card : ℝ) *
    (1 - SoficGroups.KunThomInvariantOrthogonal.kazhdanMarkovContractionFactor P S) ^ 2) +
      1 / (S.card : ℝ)))

theorem rangeConst_nonneg {G : Type} [Group G] (P : SoficGroups.KazhdanPair.{0, 0} G)
    (S : Finset G) {h : ℝ} (hh : 0 < h) : 0 ≤ rangeConst P S h := by
  unfold rangeConst
  positivity

/-- **The cluster system of a core.** -/
theorem exists_radius_clusterSystem {G : Type} [Group G]
    (P : SoficGroups.KazhdanPair.{0, 0} G) (S : Finset G) (hone : (1 : G) ∈ S)
    (hcover : P.generators ⊆ S) (hsymm : ∀ g ∈ S, g⁻¹ ∈ S)
    (w : G → List ↥S) (hw : ∀ g, wordValue (w g) = g)
    (hwS : ∀ s : ↥S, w (s : G) = [s])
    (h α : ℝ) (hh : 0 < h) (hα : 0 < α) (k : ℕ) :
    ∃ r : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V]
      (ρ : ↥S → Equiv.Perm V) (B : Finset V) (T₀ : ℕ),
      ρ ⟨1, hone⟩ = 1 →
      (∀ A : Finset V, h * min (A.card : ℝ) ((Fintype.card V : ℝ) - A.card) ≤
        (bdry ρ A : ℝ)) →
      LocalRel ρ B r →
      0 < T₀ →
      rangeConst P S h * (2 ^ k * (T₀ : ℝ)) ≤ h * (Fintype.card V : ℝ) →
      α ≤ h * (T₀ : ℝ) / (2 * (h + 8 * (S.card : ℝ)) * (Fintype.card V : ℝ)) →
      2 * (S.card : ℝ) * (B.card : ℝ) ≤ (T₀ : ℝ) →
      15 * (2 ^ k * (T₀ : ℝ)) < h * (Fintype.card V : ℝ) →
      ∃ X : ClusterSystem V ↥S, X.ρ = ρ ∧ X.tol = 2 ^ k * T₀ ∧
        ∀ p : Equiv.Perm V, defect ρ p ≤ 2 ^ k * T₀ →
          ∃ q : Equiv.Perm V, defect ρ q ≤ T₀ ∧
            h * (pdist p q : ℝ) ≤ 3 * 2 ^ k * (T₀ : ℝ) := by
  obtain ⟨r, hr⟩ := exists_radius_hasImprovement P S hone hcover hsymm w hw hwS h α hh hα
  refine ⟨r, ?_⟩
  intro V _ _ _ ρ B T₀ hρ1 hexp hloc hT₀ hrange hα' hB hsmall
  have hT₀R : (0 : ℝ) < T₀ := by exact_mod_cast hT₀
  have hcardpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hc := rangeConst_nonneg P S hh
  -- improvement at every scale `2^i T₀`, `i ≤ k`
  have himp : ∀ i ≤ k, SoficGroups.HasAlmostCentralizerImprovement ρ (2 ^ i * T₀) := by
    intro i hi
    have hpow : (2 : ℝ) ^ i ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hi
    have hpow1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hcast : ((2 ^ i * T₀ : ℕ) : ℝ) = 2 ^ i * (T₀ : ℝ) := by push_cast; ring
    apply hr V ρ B (2 ^ i * T₀) hρ1 hexp hloc
    · rw [hcast]
      have h1 : rangeConst P S h * (2 ^ i * (T₀ : ℝ)) ≤ rangeConst P S h * (2 ^ k * (T₀ : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hT₀R.le) hc
      exact le_trans h1 hrange
    · positivity
    · rw [hcast]
      refine le_trans hα' ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      have : (T₀ : ℝ) ≤ 2 ^ i * (T₀ : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_left this hh.le
    · rw [hcast]
      have : (T₀ : ℝ) ≤ 2 ^ i * (T₀ : ℝ) := by nlinarith
      linarith
  have hgap : (10 : ℝ) * ((2 ^ k * T₀ : ℕ) : ℝ) < h * Fintype.card V := by
    have hcast : ((2 ^ k * T₀ : ℕ) : ℝ) = 2 ^ k * (T₀ : ℝ) := by push_cast; ring
    rw [hcast]
    have : (0 : ℝ) ≤ 2 ^ k * (T₀ : ℝ) := by positivity
    linarith
  refine ⟨ClusterSystem.ofImprovement ρ (2 ^ k * T₀) h hh hexp hgap (himp k le_rfl),
    rfl, rfl, ?_⟩
  intro p hp
  apply exists_small_defect_near ρ hh hexp T₀ k (fun i hi ↦ himp i hi.le) _ p hp
  have : (0 : ℝ) ≤ h * Fintype.card V := by positivity
  have h2 : 5 * (3 * 2 ^ k * (T₀ : ℝ)) = 15 * (2 ^ k * (T₀ : ℝ)) := by ring
  rw [h2]
  linarith

end HNS

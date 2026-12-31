module

public import B0197.Profile.TotalVariation

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

theorem coordinateMap_symm_apply (x : Heis k) (m : ℤ) (y : Heis k) :
    (coordinateMap x m).symm y = x * dilation ((2 : ℝ) ^ m) y := by
  show x⁻¹⁻¹ * dilation ((2 : ℝ) ^ (-m))⁻¹ y = _
  rw [inv_inv, zpow_neg, inv_inv]

theorem coordinateMap_symm_eq_affine (x : Heis k) (m : ℤ) (y : Heis k) :
    (coordinateMap x m).symm y = affineHomeomorph (dilation ((2 : ℝ) ^ (-m)) x)
      (zpow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)) y := by
  rw [coordinateMap_symm_apply, affineHomeomorph_apply, dilation_mul, dilation_dilation,
    ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, dilation_one_left]

theorem layerTransform_zero (hk : 0 < k) (j : ℤ) :
    layerTransform hk j (0 : StrongDual ℝ (HorizontalFields k)) = 0 :=
  ext_inner_right ℝ fun b => by
    rw [inner_layerTransform, inner_zero_left]
    rfl

theorem layerTransform_sum_eq_zero (hk : 0 < k) (j : ℤ) {ι : Type*} (s : Finset ι)
    (f : ι → StrongDual ℝ (HorizontalFields k)) (h : ∀ i ∈ s, layerTransform hk j (f i) = 0) :
    layerTransform hk j (∑ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, layerTransform_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, layerTransform_add, h a (Finset.mem_insert_self a s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi), add_zero]

theorem layerTransform_recenter (hk : 0 < k) (x : Heis k) (m : ℤ)
    {L : StrongDual ℝ (HorizontalFields k)} (hV : ∀ j, layerTransform hk j L = 0) (j : ℤ) :
    layerTransform hk j (pushforward (coordinateMap x m).symm L) = 0 := by
  have : Fact (0 < k) := ⟨hk⟩
  obtain ⟨σ, -, -, hrep⟩ := exists_representation L
  rw [pushforward_congr (fun y => coordinateMap_symm_eq_affine x m y) L]
  have h := norm_layerTransform_pushforward_sq hk j m (dilation ((2 : ℝ) ^ (-m)) x) hrep
  rw [hV, norm_zero] at h
  have h2 : ‖layerTransform hk j (pushforward (affineHomeomorph (dilation ((2 : ℝ) ^ (-m)) x)
      (zpow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0))) L)‖ ^ 2 = 0 := by
    rw [h]
    ring
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)

theorem pushforward_recenter (c c' : ℕ → Heis k × ℤ) (n : ℕ)
    (L : StrongDual ℝ (HorizontalFields k)) :
    pushforward (coordinateMap (c' n).1 (c' n).2)
      (pushforward (coordinateMap (c n).1 (c n).2).symm L) =
      pushforward (affineHomeomorph (relativeCenter c c' n)
        (zpow_ne_zero (scaleGap c c' n) (two_ne_zero : (2 : ℝ) ≠ 0))) L := by
  rw [pushforward_pushforward]
  refine pushforward_congr (fun y => ?_) L
  rw [Homeomorph.trans_apply, coordinateMap_eq_dilation c c' n, Homeomorph.apply_symm_apply,
    affineHomeomorph_apply]

theorem pushforward_recenter_self (τ : Heis k ≃ₜ Heis k) (L : StrongDual ℝ (HorizontalFields k)) :
    pushforward τ (pushforward τ.symm L) = L := by
  rw [pushforward_pushforward]
  refine ContinuousLinearMap.ext fun G => congrArg L (ZeroAtInftyContinuousMap.ext fun y => ?_)
  show G (τ (τ.symm y)) = G y
  rw [Homeomorph.apply_symm_apply]

def remainder (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) {P : ℕ}
    (c : Fin P → ℕ → Heis k × ℤ) (L : Fin P → StrongDual ℝ (HorizontalFields k)) (n : ℕ) :
    StrongDual ℝ (HorizontalFields k) :=
  Λ n - ∑ p, pushforward (coordinateMap (c p n).1 (c p n).2).symm (L p)

theorem pushforward_remainder_apply (τ : Heis k ≃ₜ Heis k)
    (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) {P : ℕ} (c : Fin P → ℕ → Heis k × ℤ)
    (L : Fin P → StrongDual ℝ (HorizontalFields k)) (n : ℕ) (G : HorizontalFields k) :
    pushforward τ (remainder Λ c L n) G = pushforward τ (Λ n) G -
      ∑ p, pushforward τ (pushforward (coordinateMap (c p n).1 (c p n).2).symm (L p)) G := by
  simp only [pushforward_apply, remainder, sub_apply,
    sum_apply]

theorem layerTransform_remainder (hk : 0 < k) (Λ : ℕ → StrongDual ℝ (HorizontalFields k))
    {P : ℕ} (c : Fin P → ℕ → Heis k × ℤ) (L : Fin P → StrongDual ℝ (HorizontalFields k))
    (hV : ∀ p j, layerTransform hk j (L p) = 0) (n : ℕ) (j : ℤ) :
    layerTransform hk j (remainder Λ c L n) = layerTransform hk j (Λ n) := by
  rw [remainder, layerTransform_sub, layerTransform_sum_eq_zero hk j _ _
    fun p _ => layerTransform_recenter hk _ _ (hV p) j, sub_zero]

theorem energyVanishes_remainder {hk : 0 < k} {Λ : ℕ → StrongDual ℝ (HorizontalFields k)}
    (hE : EnergyVanishes hk Λ) {P : ℕ} (c : Fin P → ℕ → Heis k × ℤ)
    (L : Fin P → StrongDual ℝ (HorizontalFields k)) (hV : ∀ p j, layerTransform hk j (L p) = 0) :
    EnergyVanishes hk (remainder Λ c L) := by
  intro ε hε
  filter_upwards [hE ε hε] with n hn J
  have e : layerEnergy hk J (remainder Λ c L n) = layerEnergy hk J (Λ n) := by
    rw [layerEnergy, layerEnergy]
    exact Finset.sum_congr rfl fun j _ => by rw [layerTransform_remainder hk Λ c L hV]
  rw [e]
  exact hn J

theorem norm_remainder_le (Λ : ℕ → StrongDual ℝ (HorizontalFields k)) {P : ℕ}
    (c : Fin P → ℕ → Heis k × ℤ) (L : Fin P → StrongDual ℝ (HorizontalFields k)) (n : ℕ) :
    ‖remainder Λ c L n‖ ≤ ‖Λ n‖ + ∑ p, ‖L p‖ := by
  have h1 := norm_sum_le (Finset.univ : Finset (Fin P))
    fun p => pushforward (coordinateMap (c p n).1 (c p n).2).symm (L p)
  have h2 : ∑ p, ‖pushforward (coordinateMap (c p n).1 (c p n).2).symm (L p)‖ ≤ ∑ p, ‖L p‖ :=
    Finset.sum_le_sum fun p _ => norm_pushforward_le _ _
  have h3 := norm_sub_le (Λ n) (∑ p, pushforward (coordinateMap (c p n).1 (c p n).2).symm (L p))
  rw [remainder]
  linarith

end

end B0197

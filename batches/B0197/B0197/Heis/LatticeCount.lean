module

public import B0197.Product.PartialSumBound
public import B0197.Heis.Covering

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology Metric

noncomputable section

variable {k : ℕ} [Fact (0 < k)]

theorem card_le_of_separated (hk : 0 < k) {ρ : ℝ} (hρ : 0 ≤ ρ) (y : Heis k) (S : Finset (Heis k))
    (hS : ∀ γ ∈ S, heisDist γ y ≤ ρ) (hsep : ∀ γ ∈ S, ∀ γ' ∈ S, γ ≠ γ' → 1 ≤ heisDist γ γ') :
    (S.card : ℝ) ≤ (3 * ρ + 1) ^ (2 * k + 2) := by
  set V := volume.real (closedBall (1 : Heis k) 1) with hV
  have hV0 : 0 < V := volume_closedBall_one_pos
  have hball : ∀ (x : Heis k) {r : ℝ}, 0 < r →
      volume.real (closedBall x r) = r ^ (2 * k + 2) * V := fun x r hr => by
    rw [measureReal_def, volume_closedBall_eq hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  have hdisj : (S : Set (Heis k)).PairwiseDisjoint fun γ => closedBall γ (1 / 3) := by
    intro γ hγ γ' hγ' hne
    refine Set.disjoint_left.2 fun z hz hz' => ?_
    rw [mem_closedBall, dist_eq_heisDist] at hz hz'
    have h1 := hsep γ hγ γ' hγ' hne
    have h2 := heisDist_triangle hk γ z γ'
    rw [heisDist_comm γ z] at h2
    linarith
  have hsub : (⋃ γ ∈ S, closedBall γ (1 / 3)) ⊆ closedBall y (ρ + 1 / 3) := by
    intro z hz
    obtain ⟨γ, hγ, hz⟩ := Set.mem_iUnion₂.1 hz
    rw [mem_closedBall, dist_eq_heisDist] at hz ⊢
    have h1 := hS γ hγ
    have h2 := heisDist_triangle hk z γ y
    linarith
  have hmeas : volume (⋃ γ ∈ S, closedBall γ (1 / 3)) = ∑ γ ∈ S, volume (closedBall γ (1 / 3)) :=
    measure_biUnion_finset hdisj fun γ _ => measurableSet_closedBall
  have hle : volume.real (⋃ γ ∈ S, closedBall γ (1 / 3)) ≤
      volume.real (closedBall y (ρ + 1 / 3)) :=
    measureReal_mono hsub measure_closedBall_lt_top.ne
  have hsum : volume.real (⋃ γ ∈ S, closedBall γ (1 / 3)) =
      S.card * ((1 / 3) ^ (2 * k + 2) * V) := by
    rw [measureReal_def, hmeas, ENNReal.toReal_sum fun γ _ => measure_closedBall_lt_top.ne]
    rw [Finset.sum_congr rfl fun γ _ => (by rw [← measureReal_def, hball γ (by norm_num)] :
      (volume (closedBall γ (1 / 3))).toReal = (1 / 3) ^ (2 * k + 2) * V)]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hball y (by positivity)] at hle
  have h3 : (S.card : ℝ) * (1 / 3) ^ (2 * k + 2) ≤ (ρ + 1 / 3) ^ (2 * k + 2) := by
    refine le_of_mul_le_mul_right ?_ hV0
    rw [mul_assoc]
    exact hle
  have e : (3 * ρ + 1) ^ (2 * k + 2) = (ρ + 1 / 3) ^ (2 * k + 2) / (1 / 3) ^ (2 * k + 2) := by
    rw [← div_pow]
    congr 1
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  exact h3

theorem card_lattice_le (hk : 0 < k) {ρ : ℝ} (hρ : 0 ≤ ρ) (y : Heis k) (S : Finset (Heis k))
    (hS : ∀ γ ∈ S, γ ∈ lattice k ∧ heisDist γ y ≤ ρ) :
    (S.card : ℝ) ≤ (3 * ρ + 1) ^ (2 * k + 2) :=
  card_le_of_separated hk hρ y S (fun γ hγ => (hS γ hγ).2) fun γ hγ γ' hγ' hne =>
    one_le_heisDist_of_ne hk (g := ⟨γ, (hS γ hγ).1⟩) (h := ⟨γ', (hS γ' hγ').1⟩)
      fun h => hne (congrArg Subtype.val h)

theorem card_dilated_lattice_le (hk : 0 < k) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hr : 0 < r) (y : Heis k)
    (S : Finset (Heis k)) (hS : ∀ γ ∈ S, γ ∈ lattice k ∧ heisDist (dilation r γ) y ≤ ρ * r) :
    (S.card : ℝ) ≤ (3 * ρ + 1) ^ (2 * k + 2) := by
  refine card_lattice_le hk hρ (dilation r⁻¹ y) S fun γ hγ => ⟨(hS γ hγ).1, ?_⟩
  have h := (hS γ hγ).2
  have e : heisDist (dilation r γ) y = r * heisDist γ (dilation r⁻¹ y) := by
    rw [← heisDist_dilation hk hr, dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one_left]
  rw [e] at h
  nlinarith

end

end B0197

module

public import B0172.Stability.Coordinates
public import B0172.Gaussian.GramLaw
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

namespace B0172

open Set Metric
open scoped RealInnerProductSpace

theorem finite_of_inner_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set ℕ} {u : ℕ → E} (hu : ∀ i ∈ S, u i ≠ 0)
    (hobt : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪u i, u j⟫ ≤ 0) : S.Finite := by
  set e : ℕ → E := fun i ↦ ‖u i‖⁻¹ • u i
  have he : ∀ i ∈ S, ‖e i‖ = 1 := fun i hi ↦ by
    simp only [e, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu i hi))
  have hdist : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ dist (e i) (e j) := by
    intro i hi j hj hij
    have hin : ⟪e i, e j⟫ ≤ 0 := by
      simp only [e, real_inner_smul_left, real_inner_smul_right]
      have := hobt i hi j hj hij
      have h1 : 0 ≤ ‖u i‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
      have h2 : 0 ≤ ‖u j‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
      nlinarith [mul_nonneg h1 h2]
    have h2 : 2 ≤ ‖e i - e j‖ ^ 2 := by
      rw [norm_sub_sq_real, he i hi, he j hj]
      linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (e i - e j)]
  obtain ⟨t, ht, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : E) 1).totallyBounded (1 / 2) (by norm_num)
  have hy : ∀ i ∈ S, ∃ y ∈ t, e i ∈ ball y (1 / 2) := fun i hi ↦ by
    have hmem : e i ∈ closedBall (0 : E) 1 := by
      rw [mem_closedBall, dist_zero_right, he i hi]
    simpa using hcov hmem
  choose! f hft hfb using hy
  refine Set.Finite.of_finite_image (f := f) (ht.subset ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    exact hft i hi
  · intro i hi j hj hij
    by_contra hne
    have h1 := hfb i hi
    have h2 := hfb j hj
    rw [mem_ball] at h1 h2
    rw [hij] at h1
    have := (dist_triangle_right (e i) (e j) (f j)).trans_lt (by linarith : dist (e i) (f j) +
      dist (e j) (f j) < 1)
    linarith [hdist i hi j hj hne]

theorem exists_pivots {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → c i j = 0) {S : Set ℕ}
    (hS : ∀ N₀, ∃ i ∈ S, ∃ j, N₀ ≤ j ∧ c i j ≠ 0) :
    ∃ ι p : ℕ → ℕ, (∀ r, ι r ∈ S) ∧ (∀ r, c (ι r) (p r) ≠ 0) ∧
      (∀ r s, r < s → ι r < p s) ∧ StrictMono ι := by
  choose f hfS g hg hfg using hS
  have hgf : ∀ N₀, g N₀ ≤ f N₀ := fun N₀ ↦ by
    by_contra h
    exact hfg N₀ (hc _ _ (not_le.1 h))
  set N : ℕ → ℕ := fun r ↦ Nat.rec 0 (fun _ b ↦ f b + 1) r
  have hN : ∀ r, N (r + 1) = f (N r) + 1 := fun r ↦ rfl
  have hmono : StrictMono fun r ↦ f (N r) := by
    refine strictMono_nat_of_lt_succ fun r ↦ ?_
    have := hg (N (r + 1))
    have := hgf (N (r + 1))
    rw [hN] at *
    omega
  refine ⟨fun r ↦ f (N r), fun r ↦ g (N r), fun r ↦ hfS _, fun r ↦ hfg _, fun r s hrs ↦ ?_,
    hmono⟩
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h1 := hg (N (s + 1))
  rw [hN] at h1
  have h2 : f (N r) ≤ f (N s) := hmono.monotone (by omega)
  show f (N r) < g (N (s + 1))
  rw [hN]
  omega

theorem posDef_gram_of_pivots {c : ℕ → ℕ → ℝ} (hc : ∀ i j, i < j → c i j = 0) {d : ℕ}
    {ι p : ℕ → ℕ} (hp : ∀ r, c (ι r) (p r) ≠ 0) (hlt : ∀ r s, r < s → ι r < p s) {N : ℕ}
    (hN : ∀ r < d, ι r < N) :
    (Matrix.of fun r s : Fin d ↦
      ⟪coordinateVector c N (ι r), coordinateVector c N (ι s)⟫).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun t ht ↦ ?_
  · ext r s
    simp [Matrix.conjTranspose_apply, real_inner_comm]
  have hq : star t ⬝ᵥ ((Matrix.of fun r s : Fin d ↦
      ⟪coordinateVector c N (ι r), coordinateVector c N (ι s)⟫).mulVec t) =
      ‖∑ r, t r • coordinateVector c N (ι r)‖ ^ 2 := by
    rw [norm_sum_smul_sq_eq]
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hq]
  refine pow_pos (norm_pos_iff.2 fun h0 ↦ ?_) 2
  have hne : (Finset.univ.filter fun r ↦ t r ≠ 0).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact ht (funext fun r ↦ by simpa using h (Finset.mem_univ r))
  set s := (Finset.univ.filter fun r ↦ t r ≠ 0).max' hne
  have hs : t s ≠ 0 := by
    have := Finset.max'_mem _ hne
    simpa using this
  have hsmax : ∀ r, s < r → t r = 0 := fun r hr ↦ by
    by_contra h
    have := Finset.le_max' (Finset.univ.filter fun r ↦ t r ≠ 0) r
      (Finset.mem_filter.2 ⟨Finset.mem_univ r, h⟩)
    exact absurd hr (not_lt.2 this)
  have hpN : p s < N := by
    have h1 := hN s s.2
    by_contra h
    exact hp s (hc _ _ (by omega))
  have hcoord := congrArg (fun y : EuclideanSpace ℝ (Fin N) ↦ y ⟨p s, hpN⟩) h0
  simp only [PiLp.zero_apply] at hcoord
  have e : (∑ r, t r • coordinateVector c N (ι r)) ⟨p s, hpN⟩ = t s * c (ι s) (p s) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single s]
    · simp [coordinateVector]
    · intro r _ hrs
      rcases lt_or_gt_of_ne hrs with h | h
      · have : c (ι r) (p s) = 0 := hc _ _ (hlt r s (by exact_mod_cast h))
        simp [coordinateVector, this]
      · simp [hsmax r h]
    · simp
  rw [e] at hcoord
  exact mul_ne_zero hs (hp s) hcoord

end B0172

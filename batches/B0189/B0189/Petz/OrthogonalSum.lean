module

public import B0189.Petz.ProjectionOverlap

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix Filter Topology
open scoped ComplexOrder

open Module
open scoped InnerProductSpace

variable {K d : ℕ}

def coordinateVector (t : Fin K) := EuclideanSpace.single t (1 : ℂ)

theorem inner_tensorFamily_coordinateVector
    (U V : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (x : ∀ t, U t) (y : ∀ t, V t) :
    ⟪tensorFamily coordinateVector U x, tensorFamily coordinateVector V y⟫_ℂ =
      ∑ t, ⟪(x t : EuclideanSpace ℂ (Fin d)), (y t : EuclideanSpace ℂ (Fin d))⟫_ℂ := by
  rw [tensorFamily_apply, tensorFamily_apply, sum_inner]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [inner_sum, Finset.sum_eq_single t]
  · simp [inner_tensorMap, coordinateVector]
  · intro j _ hj
    have he : ⟪coordinateVector t, coordinateVector j⟫_ℂ = 0 :=
      EuclideanSpace.orthonormal_single.2 (Ne.symm hj)
    rw [inner_tensorMap, he, zero_mul]
  · simp

theorem norm_sq_tensorFamily_coordinateVector
    (U : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d))) (x : ∀ t, U t) :
    ‖tensorFamily coordinateVector U x‖ ^ 2 = ∑ t, ‖x t‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_tensorFamily_coordinateVector,
    RCLike.re_to_complex, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
  rfl

theorem inner_tensorFamily_le (U V : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t, ∀ x ∈ U t, ∀ y ∈ V t, ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖)
    (x : ∀ t, U t) (y : ∀ t, V t) :
    ‖⟪tensorFamily coordinateVector U x, tensorFamily coordinateVector V y⟫_ℂ‖ ≤
      ε * ‖tensorFamily coordinateVector U x‖ * ‖tensorFamily coordinateVector V y‖ := by
  rw [inner_tensorFamily_coordinateVector, mul_assoc]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ t, ε * (‖x t‖ * ‖y t‖) := Finset.sum_le_sum fun t _ => by
          rw [← mul_assoc]
          exact h t _ (x t).2 _ (y t).2
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ hε
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
        norm_sq_tensorFamily_coordinateVector, norm_sq_tensorFamily_coordinateVector]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem exists_projections_of_le {G : Graph} {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (A : Submodule ℂ E)
    (B : Fin G.n → Submodule ℂ E) (hBA : ∀ v, B v ≤ A)
    {r : ℕ} (hr : ∀ v, r ≤ finrank ℂ (B v)) {ε : ℝ} (hε : 0 ≤ ε)
    (hinner : ∀ v w, ¬ G.rel v w → ∀ x ∈ B v, ∀ y ∈ B w,
      ‖⟪x, y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) :
    ∃ P : Fin G.n → Matrix (Fin (finrank ℂ A)) (Fin (finrank ℂ A)) ℂ,
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧
        ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ ε := by
  let C := fun v => (B v).comap A.subtype
  have hC : ∀ v, r ≤ finrank ℂ (C v) := by
    intro v
    have he : finrank ℂ (C v) = finrank ℂ (B v) :=
      (Submodule.comapSubtypeEquivOfLe (hBA v)).finrank_eq
    rw [he]
    exact hr v
  refine exists_projections_of_inner C hC hε ?_
  intro v w h x hx y hy
  exact hinner v w h x hx y hy

set_option maxHeartbeats 300000 in
theorem exists_projections_of_layers {G : Graph}
    (U : Fin G.n → Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    (W : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)))
    {r : ℕ} (hr : ∀ v, r ≤ ∑ t, finrank ℂ (U v t)) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1 / 2)
    (h : ∀ v t, ∀ z ∈ (W t)ᗮ, ‖(U v t).starProjection z‖ ≤ b * ‖z‖)
    (ho : ∀ v w, ¬ G.rel v w → ∀ t, U v t ⟂ U w t) :
    ∃ (m : ℕ) (P : Fin G.n → Matrix (Fin m) (Fin m) ℂ), m = ∑ t, finrank ℂ (W t) ∧
      (∀ v, IsStarProjection (P v) ∧ (P v).rank = r) ∧
        ∀ v w, ¬ G.rel v w → ‖toEuclideanCLM (𝕜 := ℂ) (P v * P w)‖ ≤ 4 * b := by
  let V := fun v t => (U v t).map (W t).starProjection.toLinearMap
  have hc : ∀ v t, ∀ x ∈ U v t, ‖x - (W t).starProjection x‖ ≤ b * ‖x‖ :=
    fun v t _ hx => norm_sub_starProjection_le hb (h v t) hx
  have hv : ∀ v t, finrank ℂ (V v t) = finrank ℂ (U v t) :=
    fun v t => finrank_map_starProjection (by linarith : b < 1) (hc v t)
  let A := LinearMap.range (tensorFamily coordinateVector W)
  let B := fun v => LinearMap.range (tensorFamily coordinateVector (V v))
  have hBA : ∀ v, B v ≤ A := by
    rintro v _ ⟨x, rfl⟩
    have hV : ∀ t, V v t ≤ W t := by
      rintro t _ ⟨y, _, rfl⟩
      exact (W t).starProjection_apply_mem y
    exact ⟨fun t => ⟨x t, hV t (x t).2⟩, by rw [tensorFamily_apply, tensorFamily_apply]⟩
  have hdim : ∀ D : Fin K → Submodule ℂ (EuclideanSpace ℂ (Fin d)),
      finrank ℂ (LinearMap.range (tensorFamily coordinateVector D)) =
        ∑ t, finrank ℂ (D t) := fun D => by
    have hli : LinearIndependent ℂ (coordinateVector (K := K)) :=
      EuclideanSpace.orthonormal_single.linearIndependent
    rw [LinearMap.finrank_range_of_inj (tensorFamily_injective hli D), Module.finrank_pi_fintype]
  have hC : ∀ v, r ≤ finrank ℂ (B v) := by
    intro v
    unfold B
    rw [hdim]
    simpa only [hv] using hr v
  have hinner : ∀ v w, ¬ G.rel v w → ∀ x ∈ B v, ∀ y ∈ B w,
      ‖⟪x, y⟫_ℂ‖ ≤ 4 * b * ‖x‖ * ‖y‖ := by
    rintro v w hvw _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact inner_tensorFamily_le (V v) (V w) (by positivity) (fun t =>
      inner_map_starProjection_le (ho v w hvw t) hb hb' (hc w t) (hc v t)) x y
  obtain ⟨P, hP, hPo⟩ := exists_projections_of_le A B hBA hC (by positivity) hinner
  exact ⟨_, P, hdim W, hP, hPo⟩

end B0189

end

module

public import B0174.Gap.Shears
public import B0174.Gap.Fourier

@[expose] public section

namespace B0174

open Finset

noncomputable section

variable {p : ℕ} [NeZero p]

omit [NeZero p] in
theorem shearFst_neg (s : ZMod p) (x : ZMod p × ZMod p) : shearFst s (-x) = -shearFst s x := by
  unfold shearFst
  ext <;> simp; ring

omit [NeZero p] in
theorem shearSnd_neg (s : ZMod p) (x : ZMod p × ZMod p) : shearSnd s (-x) = -shearSnd s x := by
  unfold shearSnd
  ext <;> simp; ring

theorem pairChar_shearSnd (t : ZMod p) (θ x : ZMod p × ZMod p) :
    pairChar (shearSnd t θ) (shearFst (-t) x) = pairChar θ x := by
  unfold pairChar
  dsimp only [shearSnd, shearFst]
  congr 1
  ring

theorem pairChar_shearFst (t : ZMod p) (θ x : ZMod p × ZMod p) :
    pairChar (shearFst t θ) (shearSnd (-t) x) = pairChar θ x := by
  unfold pairChar
  dsimp only [shearSnd, shearFst]
  congr 1
  ring

variable {𝒦 : Type*} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦]
  (σ : Multiplicative (ZMod p × ZMod p) →* (𝒦 →ₗᵢ[ℂ] 𝒦))

theorem sum_norm_isotypicProj_shearSnd (S : ZMod p → (𝒦 →ₗᵢ[ℂ] 𝒦))
    (hS : ∀ t w, S t (S (-t) w) = w)
    (hSσ : ∀ t x w, S t (σ (Multiplicative.ofAdd x) w) =
      σ (Multiplicative.ofAdd (shearFst t x)) (S t w))
    (t : ZMod p) (v : 𝒦) (A : Finset (ZMod p × ZMod p)) :
    ∑ θ ∈ A, ‖isotypicProj σ θ v‖ ^ 2 - 2 * ‖v‖ * ‖S t v - v‖ ≤
      ∑ θ ∈ A, ‖isotypicProj σ (shearSnd t θ) v‖ ^ 2 := by
  have e : ∀ θ, ‖isotypicProj σ (shearSnd t θ) v‖ = ‖isotypicProj σ θ (S t v)‖ := fun θ =>
    norm_isotypicProj_conj σ (shearFst (-t)) (shearSnd t)
      ((Finite.injective_iff_bijective).mp (shearFst_injective _)) (shearFst_neg _)
      (pairChar_shearSnd t) (S (-t)) (S t) (fun w => by simpa using hS (-t) w) (hSσ (-t)) θ v
  simp only [e]
  exact sum_norm_isotypicProj_sq_ge σ A v (S t v) (LinearIsometry.norm_map _ _)

theorem sum_norm_isotypicProj_shearFst (T : ZMod p → (𝒦 →ₗᵢ[ℂ] 𝒦))
    (hT : ∀ t w, T t (T (-t) w) = w)
    (hTσ : ∀ t x w, T t (σ (Multiplicative.ofAdd x) w) =
      σ (Multiplicative.ofAdd (shearSnd t x)) (T t w))
    (t : ZMod p) (v : 𝒦) (A : Finset (ZMod p × ZMod p)) :
    ∑ θ ∈ A, ‖isotypicProj σ θ v‖ ^ 2 - 2 * ‖v‖ * ‖T t v - v‖ ≤
      ∑ θ ∈ A, ‖isotypicProj σ (shearFst t θ) v‖ ^ 2 := by
  have e : ∀ θ, ‖isotypicProj σ (shearFst t θ) v‖ = ‖isotypicProj σ θ (T t v)‖ := fun θ =>
    norm_isotypicProj_conj σ (shearSnd (-t)) (shearFst t)
      ((Finite.injective_iff_bijective).mp (shearSnd_injective _)) (shearSnd_neg _)
      (pairChar_shearFst t) (T (-t)) (T t) (fun w => by simpa using hT (-t) w) (hTσ (-t)) θ v
  simp only [e]
  exact sum_norm_isotypicProj_sq_ge σ A v (T t v) (LinearIsometry.norm_map _ _)

theorem sum_not_central_le (v : 𝒦) :
    ∑ θ ∈ univ.filter (fun θ => ¬ IsCentral θ), ‖isotypicProj σ θ v‖ ^ 2 ≤
      (‖σ (Multiplicative.ofAdd (1, 0)) v - v‖ ^ 2 +
        ‖σ (Multiplicative.ofAdd (0, 1)) v - v‖ ^ 2) / 2 := by
  rw [norm_rep_sub_sq, norm_rep_sub_sq, ← Finset.sum_add_distrib, Finset.sum_div,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun θ _ => ?_
  have h1 : pairChar θ (1, 0) = ZMod.stdAddChar θ.1 := by simp [pairChar]
  have h2 : pairChar θ (0, 1) = ZMod.stdAddChar θ.2 := by simp [pairChar]
  rw [h1, h2]
  have n1 := sq_nonneg ‖ZMod.stdAddChar θ.1 - 1‖
  have n2 := sq_nonneg ‖ZMod.stdAddChar θ.2 - 1‖
  have hf := sq_nonneg ‖isotypicProj σ θ v‖
  by_cases hC : IsCentral θ
  · rw [ite_eq_right (not_not.mpr hC)]
    positivity
  · rw [ite_eq_left hC]
    have h : (p : ℤ) ≤ 4 * |θ.1.valMinAbs| ∨ (p : ℤ) ≤ 4 * |θ.2.valMinAbs| := by
      by_contra h
      push Not at h
      exact hC h
    rcases h with h | h
    · have := two_le_norm_stdAddChar_sub_one_sq θ.1 h
      nlinarith
    · have := two_le_norm_stdAddChar_sub_one_sq θ.2 h
      nlinarith

theorem sub_isotypicProj_zero (v : 𝒦) :
    v - isotypicProj σ 0 v = ∑ θ ∈ univ.filter (· ≠ 0), isotypicProj σ θ v := by
  have h := sum_isotypicProj σ v
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun θ => θ ≠ 0)] at h
  have h0 : univ.filter (fun θ : ZMod p × ZMod p => ¬ θ ≠ 0) = {0} := by
    ext θ
    simp
  rw [h0, Finset.sum_singleton] at h
  exact (eq_sub_of_add_eq h).symm

theorem norm_sub_isotypicProj_zero_sq_le (v : 𝒦) (ε : ℝ)
    (hU1 : ‖σ (Multiplicative.ofAdd (1, 0)) v - v‖ ≤ ε)
    (hU2 : ‖σ (Multiplicative.ofAdd (0, 1)) v - v‖ ≤ ε)
    (S T : ZMod p → (𝒦 →ₗᵢ[ℂ] 𝒦))
    (hS : ∀ t w, S t (S (-t) w) = w)
    (hSσ : ∀ t x w, S t (σ (Multiplicative.ofAdd x) w) =
      σ (Multiplicative.ofAdd (shearFst t x)) (S t w))
    (hT : ∀ t w, T t (T (-t) w) = w)
    (hTσ : ∀ t x w, T t (σ (Multiplicative.ofAdd x) w) =
      σ (Multiplicative.ofAdd (shearSnd t x)) (T t w))
    (hS2 : ∀ t : ZMod p, (t = 2 ∨ t = -2) → ‖S t v - v‖ ≤ 2 * ε)
    (hT2 : ∀ t : ZMod p, (t = 2 ∨ t = -2) → ‖T t v - v‖ ≤ 2 * ε) :
    ‖v - isotypicProj σ 0 v‖ ^ 2 ≤ 16 * ε * ‖v‖ + 5 * ε ^ 2 := by
  have hc : ∑ θ ∈ univ.filter (fun θ => ¬ IsCentral θ), ‖isotypicProj σ θ v‖ ^ 2 ≤ ε ^ 2 := by
    refine (sum_not_central_le σ v).trans ?_
    have e1 := pow_le_pow_left₀ (norm_nonneg _) hU1 2
    have e2 := pow_le_pow_left₀ (norm_nonneg _) hU2 2
    linarith
  have c2 : ((2 : ℤ) : ZMod p) = 2 := by norm_num
  have cm2 : ((-2 : ℤ) : ZMod p) = -2 := by norm_num
  have hv := norm_nonneg v
  have key := sum_ne_zero_le_of_shear (fun θ => ‖isotypicProj σ θ v‖ ^ 2)
    (fun θ => by positivity) (4 * ε * ‖v‖) (ε ^ 2) hc
    (fun A => by
      have h := sum_norm_isotypicProj_shearSnd σ S hS hSσ ((2 : ℤ) : ZMod p) v A
      have hb := mul_le_mul_of_nonneg_left (hS2 _ (Or.inl c2)) hv
      linarith)
    (fun A => by
      have h := sum_norm_isotypicProj_shearSnd σ S hS hSσ ((-2 : ℤ) : ZMod p) v A
      have hb := mul_le_mul_of_nonneg_left (hS2 _ (Or.inr cm2)) hv
      linarith)
    (fun A => by
      have h := sum_norm_isotypicProj_shearFst σ T hT hTσ ((2 : ℤ) : ZMod p) v A
      have hb := mul_le_mul_of_nonneg_left (hT2 _ (Or.inl c2)) hv
      linarith)
    (fun A => by
      have h := sum_norm_isotypicProj_shearFst σ T hT hTσ ((-2 : ℤ) : ZMod p) v A
      have hb := mul_le_mul_of_nonneg_left (hT2 _ (Or.inr cm2)) hv
      linarith)
  rw [sub_isotypicProj_zero, norm_sum_isotypicProj_sq]
  linarith

theorem norm_rep_sub_le_of_isotypicProj (v : 𝒦) (x : ZMod p × ZMod p) :
    ‖σ (Multiplicative.ofAdd x) v - v‖ ≤ 2 * ‖v - isotypicProj σ 0 v‖ := by
  have e : σ (Multiplicative.ofAdd x) v - v =
      σ (Multiplicative.ofAdd x) (v - isotypicProj σ 0 v) - (v - isotypicProj σ 0 v) := by
    rw [map_sub, rep_isotypicProj_zero]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [LinearIsometry.norm_map]
  linarith

end

end B0174

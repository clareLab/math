module

public import B0122.Lattice.DefectPerturbation
public import B0122.Analysis.RotationBounds

@[expose] public section

namespace B0122

open B0077 hiding ampliation Configuration
open Matrix
open scoped Matrix.Norms.L2Operator

variable {k : ℕ}

theorem uniformlyA1Admissible_congr {I : Set (Finset Site)}
    {ψ φ : ∀ Λ : Finset Site, Configuration k Λ → ℂ} (h : ∀ Λ ∈ I, ψ Λ = φ Λ)
    (hψ : UniformlyA1Admissible k I ψ) : UniformlyA1Admissible k I φ := by
  obtain ⟨h1, c, hc, p, hp⟩ := hψ
  refine ⟨fun Λ hΛ => h Λ hΛ ▸ h1 Λ hΛ, c, hc, p, fun Λ hΛ => ?_⟩
  rw [← h Λ hΛ]
  exact hp Λ hΛ

theorem uniformlyA1Admissible_of_close {I : Set (Finset Site)}
    {ψ φ : ∀ Λ : Finset Site, Configuration k Λ → ℂ} (hψ : UniformlyA1Admissible k I ψ)
    (hφ1 : ∀ Λ ∈ I, star (φ Λ) ⬝ᵥ φ Λ = 1)
    (hclose : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ Λ ∈ I, ∀ B C D : Finset Site,
      C ⊆ Λ → Disjoint B C → Disjoint B D → Disjoint C D → ∀ ℓ : ℝ,
      (∀ x ∈ C, ∀ y ∈ Λ \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) →
        a1Defect (φ Λ) B C D ≤ a1Defect (ψ Λ) B C D + C₁ * Real.exp (-c₀ * ℓ)) :
    UniformlyA1Admissible k I φ := by
  obtain ⟨-, c, hc, p, hp⟩ := hψ
  obtain ⟨c₀, hc₀, C₁, hC₁, h⟩ := hclose
  refine ⟨hφ1, min c c₀, lt_min hc hc₀, p + Polynomial.C C₁, ?_⟩
  intro Λ hΛ B C D hB hC hD hBC hBD hCD ℓ hℓ hdist
  obtain ⟨-, h1⟩ := hp Λ hΛ B C D hB hC hD hBC hBD hCD ℓ hℓ hdist
  have h2 := h Λ hΛ B C D hC hBC hBD hCD ℓ hdist
  have h0 := a1Defect_nonneg (ψ Λ) hBC hBD hCD
  refine ⟨a1Defect_nonneg _ hBC hBD hCD, ?_⟩
  have he1 : Real.exp (-c * ℓ) ≤ Real.exp (-min c c₀ * ℓ) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_left c c₀)) hℓ])
  have he2 : Real.exp (-c₀ * ℓ) ≤ Real.exp (-min c c₀ * ℓ) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr (min_le_right c c₀)) hℓ])
  have hp0 : 0 ≤ p.eval (C.card : ℝ) := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.exp_pos (-c * ℓ))
    linarith
  rw [Polynomial.eval_add, Polynomial.eval_C, add_mul]
  have h3 := mul_le_mul_of_nonneg_left he1 hp0
  have h4 := mul_le_mul_of_nonneg_left he2 hC₁
  linarith

section Propagator

variable {Λ : Finset Site} {G U : ℝ → Matrix (Configuration k Λ) (Configuration k Λ) ℂ}

theorem eqOn_one_of_isPropagator (hG : ∀ s, G s = 0) (hU : IsPropagator G U) :
    Set.EqOn U (fun _ => 1) (Set.Icc 0 1) :=
  eqOn_one_of_hasDerivWithinAt_zero hU.1 fun s hs => by
    have h := hU.2 s hs
    rwa [hG] at h

theorem eqOn_rotationPath_of_isPropagator {u v : Configuration k Λ → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) {θ : ℝ}
    (hG : ∀ s, G s = (θ : ℂ) • rotationGenerator u v) (hU : IsPropagator G U) :
    Set.EqOn U (rotationPath u v θ) (Set.Icc 0 1) :=
  eqOn_rotationPath hu hv huv θ hU.1 fun s hs => by
    have h := hU.2 s hs
    rwa [hG] at h

theorem isPropagator_one (hG : ∀ s, G s = 0) : IsPropagator G (fun _ => 1) := by
  refine ⟨rfl, fun s _ => ?_⟩
  rw [hG, Matrix.zero_mul, smul_zero]
  exact hasDerivWithinAt_const s (Set.Icc (0 : ℝ) 1)
    (1 : Matrix (Configuration k Λ) (Configuration k Λ) ℂ)

theorem isPropagator_rotationPath {u v : Configuration k Λ → ℂ}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) {θ : ℝ}
    (hG : ∀ s, G s = (θ : ℂ) • rotationGenerator u v) : IsPropagator G (rotationPath u v θ) := by
  refine ⟨rotationPath_zero u v θ, fun s _ => ?_⟩
  rw [hG]
  exact hasDerivWithinAt_rotationPath hu hv huv θ s

end Propagator

theorem sum_norm_sq_sub_mulVec {Λ : Finset Site}
    (M : Matrix (Configuration k Λ) (Configuration k Λ) ℂ) (w : Configuration k Λ → ℂ) :
    ∑ c, ‖w c - (M *ᵥ w) c‖ ^ 2 = (star ((M - 1) *ᵥ w) ⬝ᵥ ((M - 1) *ᵥ w)).re := by
  rw [star_dotProduct_self_eq, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, norm_sub_rev]

theorem star_mulVec_dotProduct_self_of_unitary {Λ : Finset Site}
    {M : Matrix (Configuration k Λ) (Configuration k Λ) ℂ} (hM : Mᴴ * M = 1)
    {w : Configuration k Λ → ℂ} (hw : star w ⬝ᵥ w = 1) : star (M *ᵥ w) ⬝ᵥ (M *ᵥ w) = 1 := by
  rw [star_mulVec_dotProduct_mulVec, hM, Matrix.one_mulVec, hw]

def IsRotationFamily (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ)
    (θ : ℕ → ℝ) : Prop :=
  ∀ L, A L = 0 ∨ ∃ u v : Configuration k (box L) → ℂ, star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧
    star u ⬝ᵥ v = 0 ∧ A L = (θ L : ℂ) • rotationGenerator u v

theorem propagator_cases
    {A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ} {θ : ℕ → ℝ}
    (hA : IsRotationFamily A θ) {Λ D : Finset Site}
    {V : ℝ → Matrix (Configuration k Λ) (Configuration k Λ) ℂ}
    (hV : IsPropagator (restrictedGenerator (boxInteraction A) Λ D) V) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    V t = 1 ∨ ∃ L, ∃ e : box L = Λ, ∃ u v : Configuration k (box L) → ℂ,
      star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
      cast (congrArg (fun Λ' => Matrix (Configuration k Λ') (Configuration k Λ') ℂ) e)
        (rotationPath u v (θ L) t) = V t := by
  have hG := restrictedGenerator_boxInteraction A Λ D
  by_cases hΛ : Λ ⊆ D
  · rcases boxMatrix_cases A Λ with ⟨L, rfl⟩ | h0
    · rcases hA L with h0 | ⟨u, v, hu, hv, huv, hAL⟩
      · left
        refine eqOn_one_of_isPropagator (fun s => ?_) hV ht
        rw [hG, ite_eq_left hΛ, boxMatrix_box, h0]
      · right
        refine ⟨L, rfl, u, v, hu, hv, huv, ?_⟩
        exact (eqOn_rotationPath_of_isPropagator hu hv huv (fun s => by
          rw [hG, ite_eq_left hΛ, boxMatrix_box, hAL]) hV ht).symm
    · left
      refine eqOn_one_of_isPropagator (fun s => ?_) hV ht
      rw [hG, ite_eq_left hΛ, h0]
  · left
    refine eqOn_one_of_isPropagator (fun s => ?_) hV ht
    rw [hG, ite_eq_right hΛ]

theorem isA1Preserving_boxInteraction
    (A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ) (θ : ℕ → ℝ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hA : IsRotationFamily A θ)
    (hθ : ∀ L, 0 ≤ θ L ∧ θ L ^ 2 ≤ 4 * L * r ^ L ∧ 2 * θ L ≤ Real.exp (-1)) :
    IsA1Preserving (boxInteraction A) := by
  intro I ψ hψ D _ V hV t ht
  obtain ⟨c₀, hc₀, C₁, hC₁, hpert⟩ := exists_defect_perturbation k hr0 hr1
  have key : ∀ Λ ∈ I, ∀ M : Matrix (Configuration k Λ) (Configuration k Λ) ℂ,
      (M = 1 ∨ ∃ L, ∃ e : box L = Λ, ∃ R : Matrix (Configuration k (box L))
        (Configuration k (box L)) ℂ, Rᴴ * R = 1 ∧
        (∀ w, (star ((R - 1) *ᵥ w) ⬝ᵥ ((R - 1) *ᵥ w)).re ≤ θ L ^ 2 * (star w ⬝ᵥ w).re) ∧
        cast (congrArg (fun Λ' => Matrix (Configuration k Λ') (Configuration k Λ') ℂ) e) R =
          M) →
      star (M *ᵥ ψ Λ) ⬝ᵥ (M *ᵥ ψ Λ) = 1 ∧ ∀ B C D : Finset Site,
        C ⊆ Λ → Disjoint B C → Disjoint B D → Disjoint C D → ∀ ℓ : ℝ,
        (∀ x ∈ C, ∀ y ∈ Λ \ (B ∪ C ∪ D), ℓ ≤ latticeDist x y) →
          a1Defect (M *ᵥ ψ Λ) B C D ≤ a1Defect (ψ Λ) B C D + C₁ * Real.exp (-c₀ * ℓ) := by
    intro Λ hΛ M hM
    have hw := hψ.1 Λ hΛ
    rcases hM with rfl | ⟨L, rfl, R, hR, hRb, hc⟩
    · refine ⟨by rw [Matrix.one_mulVec]; exact hw, fun B C D _ _ _ _ ℓ _ => ?_⟩
      rw [Matrix.one_mulVec]
      have : 0 ≤ C₁ * Real.exp (-c₀ * ℓ) := by positivity
      linarith
    · have hc' : R = M := hc
      subst hc'
      have hu := star_mulVec_dotProduct_self_of_unitary hR hw
      refine ⟨hu, fun B C D hC hBC hBD hCD ℓ hdist => ?_⟩
      have hd : ∑ c, ‖ψ (box L) c - (R *ᵥ ψ (box L)) c‖ ^ 2 ≤ θ L ^ 2 := by
        rw [sum_norm_sq_sub_mulVec]
        have := hRb (ψ (box L))
        rwa [hw, Complex.one_re, mul_one] at this
      exact hpert L (ψ (box L)) (R *ᵥ ψ (box L)) hw hu (θ L) (hθ L).1 hd (hθ L).2.1
        (hθ L).2.2 B C D hC hBC hBD hCD ℓ hdist
  have cases : ∀ Λ, V Λ t = 1 ∨ ∃ L, ∃ e : box L = Λ, ∃ u v : Configuration k (box L) → ℂ,
      star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1 ∧ star u ⬝ᵥ v = 0 ∧
      cast (congrArg (fun Λ' => Matrix (Configuration k Λ') (Configuration k Λ') ℂ) e)
        (rotationPath u v (θ L) t) = V Λ t := fun Λ => propagator_cases hA (hV Λ) ht
  have hsq : ∀ L, (t * θ L) ^ 2 ≤ θ L ^ 2 := fun L => by
    have h0 := (hθ L).1
    have h1 : t * θ L ≤ θ L := by nlinarith [ht.1, ht.2]
    have h2 : 0 ≤ t * θ L := mul_nonneg ht.1 h0
    nlinarith
  constructor
  · refine uniformlyA1Admissible_of_close hψ (fun Λ hΛ => (key Λ hΛ (V Λ t) ?_).1)
      ⟨c₀, hc₀, C₁, hC₁, fun Λ hΛ => (key Λ hΛ (V Λ t) ?_).2⟩
    all_goals
      rcases cases Λ with h | ⟨L, e, u, v, hu, hv, huv, hc⟩
      · exact Or.inl h
      · refine Or.inr ⟨L, e, rotationPath u v (θ L) t, (unitary_rotationPath hu hv huv _ _).1,
          fun w => (re_star_rotationPath_sub_le hu hv huv _ _ w).trans ?_, hc⟩
        exact mul_le_mul_of_nonneg_right (hsq L) (re_star_dotProduct_self_nonneg w)
  · refine uniformlyA1Admissible_of_close hψ (fun Λ hΛ => (key Λ hΛ (V Λ t)ᴴ ?_).1)
      ⟨c₀, hc₀, C₁, hC₁, fun Λ hΛ => (key Λ hΛ (V Λ t)ᴴ ?_).2⟩
    all_goals
      rcases cases Λ with h | ⟨L, e, u, v, hu, hv, huv, hc⟩
      · left
        rw [h, conjTranspose_one]
      · refine Or.inr ⟨L, e, (rotationPath u v (θ L) t)ᴴ, ?_,
          fun w => (re_star_conjTranspose_rotationPath_sub_le hu hv huv _ _ w).trans ?_, ?_⟩
        · rw [conjTranspose_conjTranspose]
          exact (unitary_rotationPath hu hv huv _ _).2
        · exact mul_le_mul_of_nonneg_right (hsq L) (re_star_dotProduct_self_nonneg w)
        · subst e
          have hc' : rotationPath u v (θ L) t = V (box L) t := hc
          rw [← hc']
          rfl

theorem exists_isPropagator_boxInteraction
    {A : ∀ L : ℕ, Matrix (Configuration k (box L)) (Configuration k (box L)) ℂ} {θ : ℕ → ℝ}
    (hA : IsRotationFamily A θ) (Λ : Finset Site) :
    ∃ U, IsPropagator (restrictedGenerator (boxInteraction A) Λ Λ) U := by
  have hG := restrictedGenerator_boxInteraction A Λ Λ
  rcases boxMatrix_cases A Λ with ⟨L, rfl⟩ | h0
  · rcases hA L with h0 | ⟨u, v, hu, hv, huv, hAL⟩
    · exact ⟨_, isPropagator_one fun s => by
        rw [hG, ite_eq_left (Finset.Subset.refl _), boxMatrix_box, h0]⟩
    · exact ⟨_, isPropagator_rotationPath hu hv huv fun s => by
        rw [hG, ite_eq_left (Finset.Subset.refl _), boxMatrix_box, hAL]⟩
  · exact ⟨_, isPropagator_one fun s => by rw [hG, ite_eq_left (Finset.Subset.refl _), h0]⟩

end B0122

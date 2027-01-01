module

public import B0206.Embedding.WSpace
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

namespace B0206.Embedding

noncomputable section

open B0206 B0206.Base

def HasForestBounds (p : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  (∀ r s K : ℝ, 1 < r → 1 < s → (∀ T : HilbertForest, T.toNormed.TransferLE 2 →
      MatrixBoundFun (T.toNormed.wNorm p) (conj s) (conj r) K) → MatrixBound E r s K) ∧
  ∀ (N : ℕ) (K : ℝ), (∀ T : HilbertForest, T.toNormed.TransferLE 2 →
      OrthoBoundFun (T.toNormed.wNorm p) N K) → OrthoBound E N K

theorem kappa_pos {p : ℝ} (hp : 1 < p) : 0 < kappa p := by
  have h1 : (2 : ℝ) ^ (-1 / p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (div_neg_of_neg_of_pos (by norm_num)
      (by linarith))
  have h2 : 1 < (2 : ℝ) ^ (1 - 1 / p) := by
    refine Real.one_lt_rpow (by norm_num) ?_
    have : 1 / p < 1 := by rw [div_lt_one (by linarith)]; exact hp
    linarith
  unfold kappa
  have a1 : 0 < (1 - (2 : ℝ) ^ (-1 / p))⁻¹ := inv_pos.2 (by linarith)
  have a2 : 0 < ((2 : ℝ) ^ (1 - 1 / p) - 1)⁻¹ := inv_pos.2 (by linarith)
  linarith

theorem exists_functional_range {M V : Type} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (R : M →ₗ[ℝ] V) (f : M →ₗ[ℝ] ℝ)
    (hf : ∀ a, R a = 0 → f a = 0) :
    ∃ φ : StrongDual ℝ (LinearMap.range R), ∀ a, φ ⟨R a, LinearMap.mem_range_self R a⟩ = f a := by
  let g : (M ⧸ LinearMap.ker R) →ₗ[ℝ] ℝ := (LinearMap.ker R).liftQ f fun a ha => hf a ha
  let ψ : LinearMap.range R →ₗ[ℝ] ℝ := g ∘ₗ R.quotKerEquivRange.symm.toLinearMap
  refine ⟨LinearMap.toContinuousLinearMap ψ, fun a => ?_⟩
  have h : R.quotKerEquivRange.symm ⟨R a, LinearMap.mem_range_self R a⟩ =
      Submodule.Quotient.mk a := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk R a).symm
  change g (R.quotKerEquivRange.symm ⟨R a, LinearMap.mem_range_self R a⟩) = f a
  rw [h]
  rfl

theorem range_eq_image {M V : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
    (R : M →ₗ[ℝ] V) (v : LinearMap.range R) :
    ∃ a, v = ⟨R a, LinearMap.mem_range_self R a⟩ := by
  obtain ⟨a, ha⟩ := v.2
  exact ⟨a, Subtype.ext ha.symm⟩

theorem exists_finite_model (hWN : Auxiliary.WNormIsNorm) (hFC : Auxiliary.ForestCoupleNorms)
    (hNC : Auxiliary.ForestNormComparison) (hPerm : Auxiliary.MatrixPermanence)
    (hFSF : Auxiliary.FiniteSetForests)
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] (σ : Stratification 𝔤)
    (h2 : 2 ≤ σ.step) {p : ℝ} (hp : 1 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ S : Finset 𝔤, ∃ (E : Type) (_ : NormedAddCommGroup E)
      (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E) (φ : 𝔤 → E),
      (∀ x y, ‖φ x - φ y‖ ≤ 4 * carnotCaratheodoryDist σ x y) ∧ φ 0 = 0 ∧
      (∀ x ∈ S, ∀ y ∈ S, carnotCaratheodoryDist σ x y ≤ 200 * kappa p * A * ‖φ x - φ y‖) ∧
      HasForestBounds p E := by
  obtain ⟨A, hA, hS⟩ := hFSF 𝔤 σ h2
  refine ⟨A, hA, fun S => ?_⟩
  obtain ⟨T, ι, _, _, rec, u, hT, hLip, hAb, hsep⟩ := hS S
  have hW := isNormFun_wNorm hWN hFC T.toNormed hp
  have hB := (hFC T.toNormed).2.1
  let R : (ι → ℝ) →ₗ[ℝ] NormFunSpace (T.toNormed.wNorm p) hW :=
    (NormFunSpace.toSpace _ hW).toLinearMap ∘ₗ rec
  have hR : ∀ a, ‖R a‖ = T.toNormed.wNorm p (rec a) := fun a => rfl
  have key : ∀ x, ∃ φ : StrongDual ℝ (LinearMap.range R),
      ∀ a, φ ⟨R a, LinearMap.mem_range_self R a⟩ = u a x - u a 0 := by
    intro x
    refine exists_functional_range R (((LinearMap.proj x : (𝔤 → ℝ) →ₗ[ℝ] ℝ) -
      LinearMap.proj 0) ∘ₗ u) fun a ha => ?_
    have h0 : rec a = 0 := ha
    have h := hLip a x 0
    rw [h0, isNormFun_zero hB, mul_zero, zero_mul] at h
    simpa [sub_eq_zero] using abs_nonpos_iff.1 h
  choose Φ hΦ using key
  have hdiff : ∀ x y a, (Φ x - Φ y) ⟨R a, LinearMap.mem_range_self R a⟩ = u a x - u a y := by
    intro x y a
    rw [_root_.sub_apply, hΦ, hΦ]
    ring
  refine ⟨StrongDual ℝ (LinearMap.range R), inferInstance, inferInstance, inferInstance, Φ,
    fun x y => ?_, ?_, fun x hx y hy => ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by norm_num) (σ.carnotCaratheodoryDist_nonneg x y)) fun v => ?_
    obtain ⟨a, rfl⟩ := range_eq_image R v
    rw [hdiff, Real.norm_eq_abs]
    have h1 := hLip a x y
    have h2' := (hNC T.toNormed hT p hp (rec a)).1
    have h3 : ‖(⟨R a, LinearMap.mem_range_self R a⟩ : LinearMap.range R)‖ =
        T.toNormed.wNorm p (rec a) := rfl
    rw [h3]
    have hd := σ.carnotCaratheodoryDist_nonneg x y
    nlinarith
  · ext v
    obtain ⟨a, rfl⟩ := range_eq_image R v
    rw [hΦ, sub_self, _root_.zero_apply]
  · by_cases hxy : x = y
    · rw [hxy, σ.carnotCaratheodoryDist_self]
      have hn : 0 ≤ ‖Φ y - Φ y‖ := ContinuousLinearMap.opNorm_nonneg _
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (kappa_pos hp).le) hA.le) hn
    obtain ⟨ν, hν⟩ := hsep x hx y hy hxy
    have hle := ContinuousLinearMap.le_opNorm (Φ x - Φ y)
      ⟨R (Pi.single ν 1), LinearMap.mem_range_self R _⟩
    rw [hdiff, Real.norm_eq_abs] at hle
    have h3 : ‖(⟨R (Pi.single ν 1), LinearMap.mem_range_self R _⟩ : LinearMap.range R)‖ =
        T.toNormed.wNorm p (rec (Pi.single ν 1)) := rfl
    rw [h3] at hle
    have hW2 := (hNC T.toNormed hT p hp (rec (Pi.single ν 1))).2
    have hAν := hAb ν
    have hk := (kappa_pos hp).le
    have hn := ContinuousLinearMap.opNorm_nonneg (Φ x - Φ y)
    have hWn := hW.nonneg (rec (Pi.single ν 1))
    calc carnotCaratheodoryDist σ x y
        ≤ 100 * (‖Φ x - Φ y‖ * T.toNormed.wNorm p (rec (Pi.single ν 1))) := by linarith
      _ ≤ 100 * (‖Φ x - Φ y‖ * (2 * kappa p * A)) := by
          gcongr
          calc T.toNormed.wNorm p (rec (Pi.single ν 1))
              ≤ 2 * kappa p * T.toNormed.normA (rec (Pi.single ν 1)) := hW2
            _ ≤ 2 * kappa p * A := by gcongr
      _ = 200 * kappa p * A * ‖Φ x - Φ y‖ := by ring
  · refine ⟨fun r s K hr hs hM => ?_, fun N K hO => ?_⟩
    · have hV : MatrixBound (NormFunSpace (T.toNormed.wNorm p) hW) (conj s) (conj r) K :=
        (NormFunSpace.matrixBound_iff _ hW _ _ _).2 (hM T hT)
      have hU := ((hPerm.1 _ (LinearMap.range R) (conj s) (conj r) K 0).1 hV)
      exact ((hPerm.2.1 (LinearMap.range R) r s K 0 hr hs).1 hU)
    · have hV : OrthoBound (NormFunSpace (T.toNormed.wNorm p) hW) N K :=
        (NormFunSpace.orthoBound_iff _ hW _ _).2 (hO T hT)
      have hU := ((hPerm.1 _ (LinearMap.range R) 1 1 K N).2 hV)
      exact ((hPerm.2.1 (LinearMap.range R) 2 2 K N (by norm_num) (by norm_num)).2.1 hU)

end

end B0206.Embedding

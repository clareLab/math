module

public import B0084.Basic
public import B0084.Cone.EqualityCase
public import B0084.Cone.HalfSpace
public import B0084.Cone.NormalForm
public import B0084.Statements.Main

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

theorem polyhedralConeFirstMomentEquality : Statements.PolyhedralConeFirstMomentEquality := by
  intro d hd K hK hp0
  by_cases hKuniv : K = univ
  · subst hKuniv
    have hp : gaussianMass (univ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
      simp [gaussianMass]
    have hS : planarSector d hd (π * 1) = univ := by
      ext x
      simp [planarSector]
    rw [hp, hS, mul_one, sin_pi, zero_div, gaussianFirstMoment, setIntegral_univ,
      integral_id_stdGaussian, norm_zero]
    exact iff_of_true rfl ⟨LinearIsometryEquiv.refl ℝ _,
      (image_univ_of_surjective (LinearIsometryEquiv.refl ℝ _).surjective).symm⟩
  obtain ⟨N, y, hKy⟩ := hK
  obtain ⟨M, hM, u, hu, hKu⟩ := exists_polyCone_of_ne_univ y (by rw [← hKy]; exact hKuniv)
  rw [← hKy] at hKu
  obtain ⟨M, hM, u, hu, hKu, hdist⟩ := exists_minimal_polyCone ⟨M, hM, u, hu, hKu⟩
  have : NeZero M := ⟨by omega⟩
  have hu0 : u ⟨0, by omega⟩ ≠ 0 := by
    rw [← norm_ne_zero_iff, hu]
    norm_num
  have hhalf : gaussianMass K ≤ 1 / 2 := by
    rw [← hKu]
    exact gaussianMass_le_half hu0 fun x hx ↦ hx ⟨0, by omega⟩
  have hKc : IsClosed K := hKu ▸ isClosed_polyCone u
  have hS : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  set p := gaussianMass K
  constructor
  · intro hb
    obtain ⟨f₀, f₁, h₀, h₁, h₀₁, hKs⟩ : ∃ f₀ f₁ : EuclideanSpace ℝ (Fin d), ‖f₀‖ = 1 ∧
        ‖f₁‖ = 1 ∧ ⟪f₀, f₁⟫ = 0 ∧
          K = {y | |⟪f₁, y⟫| * cos (π * p) ≤ ⟪f₀, y⟫ * sin (π * p)} := by
      rcases hhalf.lt_or_eq with hlt | heq
      · have hmK : ‖scaledFirstMoment K‖ = sin (π * p) := by
          rw [scaledFirstMoment, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb]
          field_simp
        have hθ0 : 0 < π * p := mul_pos pi_pos hp0
        have hθ1 : π * p < π / 2 := by nlinarith [pi_pos]
        have hsin1 : sin (π * p) < 1 := by
          rw [← sin_pi_div_two]
          exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl hθ1
        obtain ⟨n, e, hn, he, hne', k, hk, hKs⟩ :=
          exists_sector_of_arcsin_eq_pi_mul_gaussianMass u hu hdist (hKu ▸ hp0)
            (by rw [hKu, hmK]; exact hsin1) (by
              rw [hKu]
              show arcsin ‖scaledFirstMoment K‖ = π * p
              rw [hmK, arcsin_sin (by linarith) hθ1.le])
        rw [hKu] at hKs
        set θ := arctan k⁻¹ with hθdef
        have hθ0' : 0 < θ := arctan_pos.2 (inv_pos.2 hk)
        have hθ1' : θ ≤ π / 2 := (arctan_lt_pi_div_two _).le
        have hsq : 0 < √(1 + k⁻¹ ^ 2) := Real.sqrt_pos.2 (by positivity)
        have hset : K = {y | |⟪e, y⟫| * cos θ ≤ ⟪n, y⟫ * sin θ} := by
          rw [hKs]
          ext z
          simp only [mem_ofPred_eq]
          rw [hθdef, cos_arctan, sin_arctan]
          have hc : 0 < k⁻¹ / √(1 + k⁻¹ ^ 2) := div_pos (inv_pos.2 hk) hsq
          have e1 : |⟪e, z⟫| * (1 / √(1 + k⁻¹ ^ 2)) =
              k * |⟪e, z⟫| * (k⁻¹ / √(1 + k⁻¹ ^ 2)) := by
            field_simp
          rw [e1]
          constructor
          · intro h
            exact mul_le_mul_of_nonneg_right h hc.le
          · intro h
            exact le_of_mul_le_mul_right h hc
        have hmass := (sector_mass_moment hn he hne' hθ0' hθ1').1
        rw [← hset] at hmass
        have hpθ : p = θ / π := hmass
        have hθp : θ = π * p := by
          rw [hpθ]
          field_simp
        exact ⟨n, e, hn, he, hne', by rw [← hθp]; exact hset⟩
      · obtain ⟨f₁, h₁, h₀₁⟩ := exists_orthogonal_unit hd (hu ⟨0, by omega⟩)
        have hKH := eq_halfSpace_of_gaussianMass_eq_half hKc hu0
          (by rw [← hKu]; exact fun x hx ↦ hx ⟨0, by omega⟩) heq
        refine ⟨u ⟨0, by omega⟩, f₁, hu _, h₁, h₀₁, ?_⟩
        rw [heq, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two]
        conv_lhs => rw [hKH]
        ext z
        simp
    obtain ⟨Q, hQ0, hQ1⟩ := exists_linearIsometryEquiv hd h₀ h₁ h₀₁
    refine ⟨Q, ?_⟩
    rw [image_planarSector, hQ0, hQ1]
    exact hKs
  · rintro ⟨Q, hQ⟩
    have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
    rw [image_planarSector] at hQ
    have hθ0 : 0 < π * p := mul_pos pi_pos hp0
    have hθ1 : π * p ≤ π / 2 := by nlinarith [pi_pos]
    have hm := (sector_mass_moment (E := EuclideanSpace ℝ (Fin d))
      (e₀ := Q (EuclideanSpace.single ⟨0, by omega⟩ 1))
      (e₁ := Q (EuclideanSpace.single ⟨1, by omega⟩ 1)) (by rw [Q.norm_map]; exact hon.1 _)
      (by rw [Q.norm_map]; exact hon.1 _)
      (by rw [Q.inner_map_map]; exact hon.2 (by simp [Fin.ext_iff])) hθ0 hθ1).2
    rw [← hQ] at hm
    have h := congrArg norm hm
    rw [norm_smul, norm_smul, Q.norm_map, hon.1, mul_one, Real.norm_of_nonneg hS.le,
      Real.norm_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hθ0.le (by linarith [pi_pos]))] at h
    rw [gaussianFirstMoment, eq_div_iff hS.ne', mul_comm, h]

end B0084

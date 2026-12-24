module

public import B0049.Cone.Main

@[expose] public section

namespace B0084

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

theorem image_planarSector {d : ℕ} (hd : 2 ≤ d) (θ : ℝ)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Q '' planarSector d hd θ =
      {y | |⟪Q (EuclideanSpace.single ⟨1, by omega⟩ 1), y⟫| * cos θ ≤
        ⟪Q (EuclideanSpace.single ⟨0, by omega⟩ 1), y⟫ * sin θ} := by
  have h : ∀ (i : Fin d) (y : EuclideanSpace ℝ (Fin d)),
      ⟪Q (EuclideanSpace.single i 1), y⟫ = Q.symm y i := by
    intro i y
    conv_lhs => rw [← Q.apply_symm_apply y]
    rw [Q.inner_map_map, EuclideanSpace.inner_single_left]
    simp
  ext y
  simp only [mem_image, planarSector, mem_ofPred_eq, h]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨Q.symm y, hy, by simp⟩

theorem exists_linearIsometryEquiv_of_orthonormal {d : ℕ} {s : Set (Fin d)}
    {v : Fin d → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ (s.domRestrict v)) :
    ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ i ∈ s, Q (EuclideanSpace.single i 1) = v i := by
  classical
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b.repr.symm, fun i hi ↦ by rw [b.repr_symm_single, hb i hi]⟩

theorem exists_linearIsometryEquiv {d : ℕ} (hd : 2 ≤ d) {f₀ f₁ : EuclideanSpace ℝ (Fin d)}
    (h₀ : ‖f₀‖ = 1) (h₁ : ‖f₁‖ = 1) (h₀₁ : ⟪f₀, f₁⟫ = 0) :
    ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      Q (EuclideanSpace.single ⟨0, by omega⟩ 1) = f₀ ∧
        Q (EuclideanSpace.single ⟨1, by omega⟩ 1) = f₁ := by
  classical
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  have h₁₀ : ⟪f₁, f₀⟫ = 0 := by rw [real_inner_comm]; exact h₀₁
  set v : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ if i = i₀ then f₀ else f₁ with hvdef
  have hv : Orthonormal ℝ (({i₀, i₁} : Set (Fin d)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [hvdef, hne, hne.symm, h₀, h₁, h₀₁, h₁₀]
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_of_orthonormal hv
  refine ⟨Q, ?_, ?_⟩
  · rw [hQ i₀ (by simp)]
    simp [hvdef]
  · rw [hQ i₁ (by simp)]
    simp [hvdef, hne]

theorem exists_orthogonal_unit {d : ℕ} (hd : 2 ≤ d) {f₀ : EuclideanSpace ℝ (Fin d)}
    (h₀ : ‖f₀‖ = 1) : ∃ f₁ : EuclideanSpace ℝ (Fin d), ‖f₁‖ = 1 ∧ ⟪f₀, f₁⟫ = 0 := by
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hv : Orthonormal ℝ (({i₀} : Set (Fin d)).domRestrict fun _ ↦ f₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [mem_singleton_iff] at hi hj
    subst hi hj
    simp [h₀]
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_of_orthonormal hv
  have hon := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)
  refine ⟨Q (EuclideanSpace.single i₁ 1), by rw [Q.norm_map]; exact hon.1 i₁, ?_⟩
  rw [← hQ i₀ rfl, Q.inner_map_map]
  exact hon.2 hne

end B0084

module

public import B0068.Cone.Wedge
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

@[expose] public section

namespace B0068

open MeasureTheory ProbabilityTheory Real Set B0049 EuclideanGeometry
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {x : Fin k → E}

instance isOpenPosMeasure_stdGaussian : (stdGaussian E).IsOpenPosMeasure := by
  have : (gaussianReal 0 1).IsOpenPosMeasure :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  rw [stdGaussian]
  exact (show Continuous fun y : Fin (Module.finrank ℝ E) → ℝ ↦
      ∑ i, y i • stdOrthonormalBasis ℝ E i by fun_prop).isOpenPosMeasure_map
    fun z ↦ ⟨fun i ↦ (stdOrthonormalBasis ℝ E).repr z i, (stdOrthonormalBasis ℝ E).sum_repr z⟩

theorem gaussianMass_normalCone_pos {y : E} (h : y ∉ convexHull ℝ (range x \ {y})) :
    0 < gaussianMass (normalCone x y) := by
  have hfin : (range x \ {y}).Finite := (finite_range x).subset sdiff_subset
  obtain ⟨f, r, hfy, hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isClosed_convexHull (𝕜 := ℝ)) h
  set g₀ : E := -(InnerProductSpace.toDual ℝ E).symm f with hg₀
  have hg : ∀ z, ⟪z, g₀⟫ = -f z := fun z ↦ by
    rw [hg₀, inner_neg_right, real_inner_comm, InnerProductSpace.toDual_symm_apply]
  set U := ⋂ i, {g : E | x i ≠ y → ⟪x i, g⟫ < ⟪y, g⟫} with hU
  have hUo : IsOpen U := by
    refine isOpen_iInter_of_finite fun i ↦ ?_
    by_cases hi : x i = y
    · have e : {g : E | x i ≠ y → ⟪x i, g⟫ < ⟪y, g⟫} = univ := by
        ext g
        simp [hi]
      rw [e]
      exact isOpen_univ
    · have e : {g : E | x i ≠ y → ⟪x i, g⟫ < ⟪y, g⟫} = {g | ⟪x i, g⟫ < ⟪y, g⟫} := by
        ext g
        simp [hi]
      rw [e]
      exact isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  have hg₀U : g₀ ∈ U := by
    refine mem_iInter.2 fun i ↦ ?_
    intro hi
    rw [hg, hg]
    have := hf (x i) (subset_convexHull ℝ _ ⟨mem_range_self i, hi⟩)
    linarith
  have hUK : U ⊆ normalCone x y := by
    intro g hg i
    by_cases hi : x i = y
    · exact le_of_eq (by rw [hi])
    · exact (mem_iInter.1 hg i hi).le
  have hpos := hUo.measure_pos (stdGaussian E) ⟨g₀, hg₀U⟩
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono hUK)).ne' (measure_ne_top _ _)

theorem gaussianMass_normalCone_eq_zero {y y₁ y₂ : E} (h₁ : y₁ ∈ range x) (h₂ : y₂ ∈ range x)
    (h : Sbtw ℝ y₁ y y₂) : gaussianMass (normalCone x y) = 0 := by
  obtain ⟨t, ⟨ht0, ht1⟩, hy⟩ := h.mem_image_Ioo
  rw [AffineMap.lineMap_apply_module] at hy
  have hne : y - y₁ ≠ 0 := sub_ne_zero.2 h.ne_left
  obtain ⟨i₁, rfl⟩ := h₁
  obtain ⟨i₂, rfl⟩ := h₂
  have hsub : normalCone x y ⊆ {g | ⟪y - x i₁, g⟫ = 0} := by
    intro g hg
    have e1 := hg i₁
    have e2 := hg i₂
    have e : ⟪y, g⟫ = (1 - t) * ⟪x i₁, g⟫ + t * ⟪x i₂, g⟫ := by
      rw [← hy, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    show ⟪y - x i₁, g⟫ = 0
    rw [inner_sub_left]
    refine le_antisymm ?_ (by linarith)
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 e2)]
  rw [gaussianMass, measure_mono_null hsub (stdGaussian_inner_eq_zero hne), ENNReal.toReal_zero]

theorem not_collinear_of_gaussianMass_pos {a b c : E} (ha : a ∈ range x) (hb : b ∈ range x)
    (hc : c ∈ range x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : 0 < gaussianMass (normalCone x a)) (hpb : 0 < gaussianMass (normalCone x b))
    (hpc : 0 < gaussianMass (normalCone x c)) : ¬Collinear ℝ {a, b, c} := by
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact hpb.ne' (gaussianMass_normalCone_eq_zero ha hc ⟨h, hab.symm, hbc⟩)
  · exact hpc.ne' (gaussianMass_normalCone_eq_zero hb ha ⟨h, hbc.symm, hac.symm⟩)
  · exact hpa.ne' (gaussianMass_normalCone_eq_zero hc hb ⟨h, hac, hab⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem angle_pos_of_not_collinear {a b c : E} (h : ¬Collinear ℝ {a, b, c}) :
    a ≠ b ∧ c ≠ b ∧ 0 < ∠ a b c ∧ ∠ a b c < π := by
  rw [collinear_iff_eq_or_eq_or_angle_eq_zero_or_angle_eq_pi] at h
  push Not at h
  exact ⟨h.1, h.2.1, lt_of_le_of_ne (angle_nonneg _ _ _) (Ne.symm h.2.2.1),
    lt_of_le_of_ne (angle_le_pi _ _ _) h.2.2.2⟩

theorem gaussianMass_normalCone_lt_half {y y₁ y₂ : E} (h₁ : y₁ ∈ range x) (h₂ : y₂ ∈ range x)
    (h : ¬Collinear ℝ {y₁, y, y₂}) : gaussianMass (normalCone x y) < 1 / 2 := by
  obtain ⟨hne₁, hne₂, hpos, hlt⟩ := angle_pos_of_not_collinear h
  obtain ⟨i₁, rfl⟩ := h₁
  obtain ⟨i₂, rfl⟩ := h₂
  have hsub : normalCone x y ⊆ {g | ⟪x i₁ - y, g⟫ ≤ 0 ∧ ⟪x i₂ - y, g⟫ ≤ 0} := fun g hg ↦ by
    show ⟪x i₁ - y, g⟫ ≤ 0 ∧ ⟪x i₂ - y, g⟫ ≤ 0
    rw [inner_sub_left, inner_sub_left]
    exact ⟨sub_nonpos.2 (hg i₁), sub_nonpos.2 (hg i₂)⟩
  have e : ∠ (x i₁) y (x i₂) = InnerProductGeometry.angle (x i₁ - y) (x i₂ - y) := rfl
  rw [e] at hpos hlt
  have hw := gaussianMass_wedge (sub_ne_zero.2 hne₁) (sub_ne_zero.2 hne₂) hpos hlt
  have hle : gaussianMass (normalCone x y) ≤
      gaussianMass {g | ⟪x i₁ - y, g⟫ ≤ 0 ∧ ⟪x i₂ - y, g⟫ ≤ 0} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  rw [hw] at hle
  refine hle.trans_lt ?_
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem gaussianMass_normalCone_triangle {y : Fin 3 → E} (hy : ∀ j, y j ∈ range x)
    (hind : AffineIndependent ℝ y) (hx : ∀ i, x i ∈ convexHull ℝ (range y)) (j : Fin 3) :
    gaussianMass (normalCone x (y j)) = (π - ∠ (y (j + 1)) (y j) (y (j + 2))) / (2 * π) := by
  have hcases : ∀ l : Fin 3, l = j ∨ l = j + 1 ∨ l = j + 2 := by
    intro l
    fin_cases j <;> fin_cases l <;> decide
  have hrange : range y = {y (j + 1), y j, y (j + 2)} := by
    ext z
    simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨l, rfl⟩
      rcases hcases l with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hcol : ¬Collinear ℝ {y (j + 1), y j, y (j + 2)} := by
    rw [← hrange]
    exact affineIndependent_iff_not_collinear.1 hind
  obtain ⟨hne₁, hne₂, hpos, hlt⟩ := angle_pos_of_not_collinear hcol
  have e : ∠ (y (j + 1)) (y j) (y (j + 2)) =
      InnerProductGeometry.angle (y (j + 1) - y j) (y (j + 2) - y j) := rfl
  rw [e] at hpos hlt ⊢
  have hK : normalCone x (y j) =
      {g | ⟪y (j + 1) - y j, g⟫ ≤ 0 ∧ ⟪y (j + 2) - y j, g⟫ ≤ 0} := by
    ext g
    constructor
    · intro hg
      obtain ⟨i₁, hi₁⟩ := hy (j + 1)
      obtain ⟨i₂, hi₂⟩ := hy (j + 2)
      have e1 := hg i₁
      have e2 := hg i₂
      rw [hi₁] at e1
      rw [hi₂] at e2
      show ⟪y (j + 1) - y j, g⟫ ≤ 0 ∧ ⟪y (j + 2) - y j, g⟫ ≤ 0
      rw [inner_sub_left, inner_sub_left]
      exact ⟨sub_nonpos.2 e1, sub_nonpos.2 e2⟩
    · intro hg i
      obtain ⟨h1, h2⟩ := hg
      rw [inner_sub_left, sub_nonpos] at h1 h2
      refine inner_le_of_mem_convexHull (hx i) ?_
      rintro _ ⟨l, rfl⟩
      rcases hcases l with rfl | rfl | rfl
      · exact le_rfl
      · exact h1
      · exact h2
  rw [hK]
  exact gaussianMass_wedge (sub_ne_zero.2 hne₁) (sub_ne_zero.2 hne₂) hpos hlt

theorem mem_convexHull_of_gaussianMass_pos (i : Fin k) :
    x i ∈ convexHull ℝ {y | y ∈ range x ∧ 0 < gaussianMass (normalCone x y)} := by
  set C := convexHull ℝ (range x) with hC
  have hCc : IsCompact C := (finite_range x).isCompact_convexHull (𝕜 := ℝ)
  have hext : C.extremePoints ℝ ⊆ {y | y ∈ range x ∧ 0 < gaussianMass (normalCone x y)} := by
    intro y hy
    have hyr : y ∈ range x := extremePoints_convexHull_subset hy
    refine ⟨hyr, gaussianMass_normalCone_pos fun hmem ↦ ?_⟩
    have h1 := ((convex_convexHull ℝ (range x)).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.1
      hy).2
    exact h1 (convexHull_mono (sdiff_subset_sdiff_left (subset_convexHull ℝ _)) hmem)
  have hfin : {y | y ∈ range x ∧ 0 < gaussianMass (normalCone x y)}.Finite :=
    (finite_range x).subset fun y hy ↦ hy.1
  have hsub : C ⊆ convexHull ℝ {y | y ∈ range x ∧ 0 < gaussianMass (normalCone x y)} := by
    rw [← closure_convexHull_extremePoints hCc (convex_convexHull ℝ _)]
    exact closure_minimal (convexHull_mono hext) (hfin.isClosed_convexHull (𝕜 := ℝ))
  exact hsub (subset_convexHull ℝ _ (mem_range_self i))

end B0068

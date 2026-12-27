module

public import B0172.Propeller.Reflection
public import B0172.Gaussian.CameronMartin
public import B0172.Gaussian.Rectangle

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def cellNormal (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin 3) :
    EuclideanSpace ℝ (Fin n) :=
  (√3)⁻¹ • (propellerPoint u v i - propellerPoint u v j)

noncomputable def planeNormSq (u v x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2

theorem cellReflection_eq (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin 3) :
    cellReflection u v i j = hyperplaneReflection (cellNormal u v i j) := rfl

theorem planeNormSq_nonneg (u v x : EuclideanSpace ℝ (Fin n)) : 0 ≤ planeNormSq u v x := by
  unfold planeNormSq
  positivity

theorem exists_third_index {i j : Fin 3} (hij : i ≠ j) :
    ∃ l : Fin 3, l ≠ i ∧ l ≠ j ∧ (∀ m : Fin 3, m = i ∨ m = j ∨ m = l) ∧
      ∀ f : Fin 3 → ℝ, ∑ a, f a = f i + f j + f l := by
  rcases fin_three_cases i with rfl | rfl | rfl <;>
  rcases fin_three_cases j with rfl | rfl | rfl
  · exact absurd rfl hij
  · exact ⟨2, by decide, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]⟩
  · exact ⟨1, by decide, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]; ring⟩
  · exact ⟨2, by decide, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]; ring⟩
  · exact absurd rfl hij
  · exact ⟨0, by decide, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]; ring⟩
  · exact ⟨1, by decide, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]; ring⟩
  · exact ⟨0, by decide, by decide, by decide, fun f ↦ by rw [Fin.sum_univ_three]; ring⟩
  · exact absurd rfl hij

theorem sum_inner_propellerPoint (u v x : EuclideanSpace ℝ (Fin n)) :
    ∑ a : Fin 3, ⟪propellerPoint u v a, x⟫ = 0 := by
  rw [← sum_inner, sum_propellerPoint, inner_zero_left]

theorem sum_inner_propellerPoint_sq (u v x : EuclideanSpace ℝ (Fin n)) :
    ∑ a : Fin 3, ⟪propellerPoint u v a, x⟫ ^ 2 = 3 / 2 * planeNormSq u v x := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_three, propellerPoint_zero, propellerPoint_one, propellerPoint_two,
    planeNormSq]
  simp only [inner_add_left, real_inner_smul_left]
  linear_combination (⟪v, x⟫ ^ 2 / 2) * h3

theorem inner_propellerPoint_eq_of_plane {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (a : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪propellerPoint u v a, x⟫ =
      ⟪propellerPoint u v a, ⟪u, x⟫ • u + ⟪v, x⟫ • v⟫ := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  simp only [propellerPoint, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, huu, hvv, huv, hvu]
  ring

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem norm_cellNormal {i j : Fin 3} (hij : i ≠ j) : ‖cellNormal u v i j‖ = 1 :=
  norm_cellReflection_vector hu hv huv hij

omit hu hv huv in
theorem inner_cellNormal (i j : Fin 3) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪cellNormal u v i j, x⟫ =
      (√3)⁻¹ * (⟪propellerPoint u v i, x⟫ - ⟪propellerPoint u v j, x⟫) := by
  rw [cellNormal, real_inner_smul_left, inner_sub_left]

theorem norm_propellerPoint_add {i j : Fin 3} (hij : i ≠ j) :
    ‖propellerPoint u v i + propellerPoint u v j‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_propellerPoint hu hv huv, inner_propellerPoint hu hv huv,
    inner_propellerPoint hu hv huv, inner_propellerPoint hu hv huv, ite_eq_left rfl,
    ite_eq_left rfl, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  norm_num

theorem inner_cellNormal_add {i j : Fin 3} (hij : i ≠ j) :
    ⟪cellNormal u v i j, propellerPoint u v i + propellerPoint u v j⟫ = 0 := by
  rw [inner_cellNormal (u := u) (v := v), inner_add_right, inner_add_right,
    inner_propellerPoint hu hv huv, inner_propellerPoint hu hv huv,
    inner_propellerPoint hu hv huv, inner_propellerPoint hu hv huv, ite_eq_left rfl,
    ite_eq_left rfl, ite_eq_right hij, ite_eq_right (Ne.symm hij)]
  ring

theorem inner_cellNormal_self {i j : Fin 3} (hij : i ≠ j) :
    ⟪cellNormal u v i j, propellerPoint u v i⟫ = √3 / 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := by positivity
  rw [inner_cellNormal (u := u) (v := v), inner_propellerPoint hu hv huv,
    inner_propellerPoint hu hv huv, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
  field_simp
  nlinarith [h3]

omit hu hv huv in
theorem planeNormSq_eq {i j : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    planeNormSq u v x = ⟪cellNormal u v i j, x⟫ ^ 2 +
      ⟪propellerPoint u v i + propellerPoint u v j, x⟫ ^ 2 := by
  obtain ⟨l, -, -, -, hsum⟩ := exists_third_index hij
  have E1 := sum_inner_propellerPoint u v x
  have E2 := sum_inner_propellerPoint_sq u v x
  rw [hsum (fun a ↦ ⟪propellerPoint u v a, x⟫)] at E1
  rw [hsum (fun a ↦ ⟪propellerPoint u v a, x⟫ ^ 2)] at E2
  have h3 : (√3)⁻¹ ^ 2 = 1 / 3 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [inner_cellNormal (u := u) (v := v), mul_pow, h3, inner_add_left]
  set a := ⟪propellerPoint u v i, x⟫
  set b := ⟪propellerPoint u v j, x⟫
  set c := ⟪propellerPoint u v l, x⟫
  linear_combination -(2 / 3) * E2 + (2 / 3) * (c - a - b) * E1

omit hu hv huv in
theorem mem_propellerCell_of_nonneg {i j : Fin 3} (hij : i ≠ j) {z : EuclideanSpace ℝ (Fin n)}
    (hw : 0 ≤ ⟪cellNormal u v i j, z⟫)
    (he : 0 ≤ ⟪propellerPoint u v i + propellerPoint u v j, z⟫) : z ∈ propellerCell u v i := by
  obtain ⟨l, -, -, hcases, hsum⟩ := exists_third_index hij
  have E1 := sum_inner_propellerPoint u v z
  rw [hsum (fun a ↦ ⟪propellerPoint u v a, z⟫)] at E1
  rw [inner_cellNormal (u := u) (v := v)] at hw
  rw [inner_add_left] at he
  have hs : (0 : ℝ) < √3 := by positivity
  have hij' : ⟪propellerPoint u v j, z⟫ ≤ ⟪propellerPoint u v i, z⟫ := by
    by_contra h
    rw [not_le] at h
    have : (√3)⁻¹ * (⟪propellerPoint u v i, z⟫ - ⟪propellerPoint u v j, z⟫) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.2 hs) (by linarith)
    linarith
  rw [mem_propellerCell]
  intro m
  rcases hcases m with rfl | rfl | rfl
  · exact le_rfl
  · exact hij'
  · linarith

omit hu hv huv in
theorem inner_cellNormal_nonneg {i j : Fin 3} {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ propellerCell u v i) : 0 ≤ ⟪cellNormal u v i j, z⟫ := by
  rw [inner_cellNormal (u := u) (v := v)]
  have := mem_propellerCell.1 hz j
  exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 3)) (by linarith)

theorem inner_cellNormal_cellReflection {i j : Fin 3} (hij : i ≠ j)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪cellNormal u v i j, cellReflection u v i j x⟫ = -⟪cellNormal u v i j, x⟫ := by
  have hN := norm_cellNormal hu hv huv hij
  have hNN : ⟪cellNormal u v i j, cellNormal u v i j⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hN]; norm_num
  rw [cellReflection_eq, hyperplaneReflection_apply, inner_sub_right, real_inner_smul_right, hNN]
  ring

theorem inner_add_cellReflection {i j : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪propellerPoint u v i + propellerPoint u v j, cellReflection u v i j x⟫ =
      ⟪propellerPoint u v i + propellerPoint u v j, x⟫ := by
  have h0 : ⟪propellerPoint u v i + propellerPoint u v j, cellNormal u v i j⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_cellNormal_add hu hv huv hij
  rw [cellReflection_eq, hyperplaneReflection_apply, inner_sub_right, real_inner_smul_right, h0]
  ring

theorem planeNormSq_cellReflection {i j : Fin 3} (hij : i ≠ j) (x : EuclideanSpace ℝ (Fin n)) :
    planeNormSq u v (cellReflection u v i j x) = planeNormSq u v x := by
  rw [planeNormSq_eq (u := u) (v := v) hij, planeNormSq_eq (u := u) (v := v) hij x,
    inner_cellNormal_cellReflection hu hv huv hij, inner_add_cellReflection hu hv huv hij]
  ring

theorem ornsteinUhlenbeck_propellerCell_sub {i j : Fin 3} (hij : i ≠ j) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (-1 : ℝ) 1) (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) x -
      ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x =
    ∫ g, (propellerCell u v i).indicator 1 (ρ • x + √(1 - ρ ^ 2) • g) *
      (1 - exp (-(2 * ρ * ⟪cellNormal u v i j, x⟫ / (1 - ρ ^ 2)) *
        ⟪cellNormal u v i j, ρ • x + √(1 - ρ ^ 2) • g⟫))
      ∂stdGaussian (EuclideanSpace ℝ (Fin n)) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have hN := norm_cellNormal hu hv huv hij
  rw [ornsteinUhlenbeck_propellerCell_eq hu hv huv hij ρ x]
  unfold ornsteinUhlenbeck
  set s := √(1 - ρ ^ 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 h1
  have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  set N := cellNormal u v i j with hN_def
  have hRx : cellReflection u v i j x = x - (2 * ⟪N, x⟫) • N := by
    rw [cellReflection_eq, hyperplaneReflection_apply]
  have hshift : ∀ g : EuclideanSpace ℝ (Fin n), ρ • cellReflection u v i j x + s • g =
      ρ • x + s • (g + (-(2 * ρ * ⟪N, x⟫ / s)) • N) := by
    intro g
    rw [hRx, smul_add, smul_smul,
      show s * -(2 * ρ * ⟪N, x⟫ / s) = -(ρ * (2 * ⟪N, x⟫)) by field_simp]
    module
  simp_rw [hshift]
  have hmeas : MeasurableSet (propellerCell u v i) := measurableSet_propellerCell u v i
  have hF := integrable_comp_affine (linearGrowth_indicator hmeas) ρ s x
  have hexp : Integrable (fun g : EuclideanSpace ℝ (Fin n) ↦
      exp (⟪(-(2 * ρ * ⟪N, x⟫ / s)) • N, g⟫ - ‖(-(2 * ρ * ⟪N, x⟫ / s)) • N‖ ^ 2 / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    have := (integrable_exp_inner_add_sq (n := n) (β := 0) (by norm_num)
      ((-(2 * ρ * ⟪N, x⟫ / s)) • N)).mul_const
      (exp (-(‖(-(2 * ρ * ⟪N, x⟫ / s)) • N‖ ^ 2 / 2)))
    refine this.congr (ae_of_all _ fun g ↦ ?_)
    simp only [zero_mul, add_zero]
    rw [← exp_add]
    ring_nf
  have hFe : Integrable (fun g ↦ (propellerCell u v i).indicator 1 (ρ • x + s • g) *
      exp (⟪(-(2 * ρ * ⟪N, x⟫ / s)) • N, g⟫ - ‖(-(2 * ρ * ⟪N, x⟫ / s)) • N‖ ^ 2 / 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
    refine hexp.mono' (hF.aestronglyMeasurable.mul hexp.aestronglyMeasurable)
      (ae_of_all _ fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    have : |(propellerCell u v i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
        (ρ • x + s • g)| ≤ 1 := by
      by_cases hg : ρ • x + s • g ∈ propellerCell u v i <;> simp [hg]
    nlinarith [exp_pos (⟪(-(2 * ρ * ⟪N, x⟫ / s)) • N, g⟫ -
      ‖(-(2 * ρ * ⟪N, x⟫ / s)) • N‖ ^ 2 / 2)]
  rw [integral_comp_add_stdGaussian ((-(2 * ρ * ⟪N, x⟫ / s)) • N)
    (fun g ↦ (propellerCell u v i).indicator 1 (ρ • x + s • g)), ← integral_sub hF hFe]
  refine integral_congr_ae (ae_of_all _ fun g ↦ ?_)
  have hexpo : ⟪(-(2 * ρ * ⟪N, x⟫ / s)) • N, g⟫ - ‖(-(2 * ρ * ⟪N, x⟫ / s)) • N‖ ^ 2 / 2 =
      -(2 * ρ * ⟪N, x⟫ / (1 - ρ ^ 2)) * ⟪N, ρ • x + s • g⟫ := by
    rw [real_inner_smul_left, norm_smul, mul_pow, hN, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, Real.norm_eq_abs, sq_abs, ← hs2]
    field_simp
    ring
  beta_reduce
  rw [hexpo]
  ring

end Orthonormal

end B0172

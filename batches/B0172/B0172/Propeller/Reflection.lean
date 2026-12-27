module

public import B0172.Propeller.Value
public import B0172.OrnsteinUhlenbeck.Basic
public import B0172.Gaussian.Subspace

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n : ℕ}

noncomputable def propellerCell (u v : EuclideanSpace ℝ (Fin n)) (j : Fin 3) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  scoreCell (fun l : Fin 3 ↦ propellerPoint u v l) Finset.univ j

noncomputable def hyperplaneReflection (w : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ - (2 : ℝ) • (innerSL ℝ w).smulRight w

noncomputable def cellReflection (u v : EuclideanSpace ℝ (Fin n)) (i j : Fin 3) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  hyperplaneReflection ((√3)⁻¹ • (propellerPoint u v i - propellerPoint u v j))

theorem fin_three_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> decide

theorem measurableSet_propellerCell (u v : EuclideanSpace ℝ (Fin n)) (j : Fin 3) :
    MeasurableSet (propellerCell u v j) :=
  measurableSet_scoreCell _ _ _

theorem mem_propellerCell {u v x : EuclideanSpace ℝ (Fin n)} {j : Fin 3} :
    x ∈ propellerCell u v j ↔ ∀ l : Fin 3, ⟪propellerPoint u v l, x⟫ ≤ ⟪propellerPoint u v j, x⟫ :=
  ⟨fun h l ↦ h l (Finset.mem_univ l), fun h l _ ↦ h l⟩

theorem sum_propellerPoint (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ a : Fin 3, propellerPoint u v a = 0 := by
  rw [Fin.sum_univ_three, propellerPoint_zero, propellerPoint_one, propellerPoint_two]
  module

theorem hyperplaneReflection_apply (w x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneReflection w x = x - (2 * ⟪w, x⟫) • w := by
  simp [hyperplaneReflection, smul_smul]

theorem inner_hyperplaneReflection (w x t : EuclideanSpace ℝ (Fin n)) :
    ⟪hyperplaneReflection w x, t⟫ = ⟪x, hyperplaneReflection w t⟫ := by
  rw [hyperplaneReflection_apply, hyperplaneReflection_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm x w]
  ring

theorem norm_hyperplaneReflection {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1)
    (t : EuclideanSpace ℝ (Fin n)) : ‖hyperplaneReflection w t‖ = ‖t‖ := by
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hyperplaneReflection_apply,
    inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hww, real_inner_comm t w]
  ring

theorem hyperplaneReflection_hyperplaneReflection {w : EuclideanSpace ℝ (Fin n)}
    (hw : ‖w‖ = 1) (x : EuclideanSpace ℝ (Fin n)) :
    hyperplaneReflection w (hyperplaneReflection w x) = x := by
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  rw [hyperplaneReflection_apply, hyperplaneReflection_apply, inner_sub_right,
    real_inner_smul_right, hww]
  module

theorem map_hyperplaneReflection_stdGaussian {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (hyperplaneReflection w) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  map_stdGaussian_of_inner_eq _ _ (inner_hyperplaneReflection w) (norm_hyperplaneReflection hw)

section Orthonormal

variable {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
include hu hv huv

theorem inner_smul_add_smul_eq (a b c e : ℝ) :
    ⟪a • u + b • v, c • u + e • v⟫ = a * c + b * e := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    huu, hvv, huv, hvu]
  ring

theorem inner_propellerPoint (a b : Fin 3) :
    ⟪propellerPoint u v a, propellerPoint u v b⟫ = if a = b then 1 else -1 / 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rcases fin_three_cases a with rfl | rfl | rfl <;>
  rcases fin_three_cases b with rfl | rfl | rfl <;>
  simp only [propellerPoint_zero, propellerPoint_one, propellerPoint_two,
    inner_smul_add_smul_eq hu hv huv] <;>
  norm_num <;>
  nlinarith [h3]

theorem propellerPoint_injective :
    Function.Injective fun l : Fin 3 ↦ propellerPoint u v l := by
  intro a b hab
  by_contra hne
  have h := inner_propellerPoint hu hv huv a b
  simp only at hab
  rw [hab, ite_eq_right hne, inner_propellerPoint hu hv huv b b, ite_eq_left rfl] at h
  norm_num at h

theorem isPartition_propellerCell : IsPartition (propellerCell u v) :=
  isPartition_scoreCell (propellerPoint_injective hu hv huv)

theorem norm_cellReflection_vector {i j : Fin 3} (hij : i ≠ j) :
    ‖(√3)⁻¹ • (propellerPoint u v i - propellerPoint u v j)‖ = 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, inner_sub_right, inner_propellerPoint hu hv huv,
    inner_propellerPoint hu hv huv, inner_propellerPoint hu hv huv,
    inner_propellerPoint hu hv huv, ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij,
    ite_eq_right (Ne.symm hij)]
  field_simp
  nlinarith [h3]

theorem cellReflection_propellerPoint {i j : Fin 3} (hij : i ≠ j) (m : Fin 3) :
    cellReflection u v i j (propellerPoint u v m) = propellerPoint u v (Equiv.swap i j m) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs : (0 : ℝ) < √3 := by positivity
  have hc : ∀ c : ℝ, (2 * ((√3)⁻¹ * c)) • ((√3)⁻¹ • (propellerPoint u v i -
      propellerPoint u v j)) = (2 * c / 3) • (propellerPoint u v i - propellerPoint u v j) := by
    intro c
    have hi : (√3)⁻¹ * (√3)⁻¹ = 1 / 3 := by rw [← mul_inv, h3]; norm_num
    rw [smul_smul]
    congr 1
    rw [show 2 * ((√3)⁻¹ * c) * (√3)⁻¹ = 2 * c * ((√3)⁻¹ * (√3)⁻¹) by ring, hi]
    ring
  rw [cellReflection, hyperplaneReflection_apply, real_inner_smul_left, inner_sub_left,
    inner_propellerPoint hu hv huv, inner_propellerPoint hu hv huv, hc]
  by_cases hmi : m = i
  · subst hmi
    rw [Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
    module
  by_cases hmj : m = j
  · subst hmj
    rw [Equiv.swap_apply_right, ite_eq_right hij, ite_eq_left rfl]
    module
  rw [Equiv.swap_apply_of_ne_of_ne hmi hmj, ite_eq_right (Ne.symm hmi), ite_eq_right (Ne.symm hmj)]
  module

theorem mem_propellerCell_cellReflection {i j : Fin 3} (hij : i ≠ j)
    (z : EuclideanSpace ℝ (Fin n)) :
    cellReflection u v i j z ∈ propellerCell u v i ↔ z ∈ propellerCell u v j := by
  have key : ∀ l : Fin 3, ⟪propellerPoint u v l, cellReflection u v i j z⟫ =
      ⟪propellerPoint u v (Equiv.swap i j l), z⟫ := by
    intro l
    rw [real_inner_comm, cellReflection, inner_hyperplaneReflection, real_inner_comm,
      ← cellReflection, cellReflection_propellerPoint hu hv huv hij]
  rw [mem_propellerCell, mem_propellerCell]
  simp only [key, Equiv.swap_apply_left]
  constructor
  · intro h l
    have := h (Equiv.swap i j l)
    rwa [Equiv.swap_apply_self] at this
  · intro h l
    exact h _

theorem preimage_cellReflection {i j : Fin 3} (hij : i ≠ j) :
    cellReflection u v i j ⁻¹' propellerCell u v i = propellerCell u v j := by
  ext z
  exact mem_propellerCell_cellReflection hu hv huv hij z

theorem map_cellReflection_stdGaussian {i j : Fin 3} (hij : i ≠ j) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (cellReflection u v i j) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) :=
  map_hyperplaneReflection_stdGaussian (norm_cellReflection_vector hu hv huv hij)

theorem measure_propellerCell_eq (i j : Fin 3) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) (propellerCell u v j) =
      stdGaussian (EuclideanSpace ℝ (Fin n)) (propellerCell u v i) := by
  by_cases hij : i = j
  · rw [hij]
  rw [← preimage_cellReflection hu hv huv hij, ← Measure.map_apply
    (cellReflection u v i j).continuous.measurable (measurableSet_propellerCell u v i),
    map_cellReflection_stdGaussian hu hv huv hij]

theorem measureReal_propellerCell (j : Fin 3) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).real (propellerCell u v j) = 1 / 3 := by
  have h : ∑ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (propellerCell u v i) = 1 := by
    have h := sum_setIntegral (isPartition_propellerCell hu hv huv) (integrable_const (1 : ℝ))
    simpa using h
  rw [Fin.sum_univ_three] at h
  have e : ∀ i, (stdGaussian (EuclideanSpace ℝ (Fin n))).real (propellerCell u v i) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).real (propellerCell u v j) := fun i ↦ by
    rw [measureReal_def, measureReal_def, measure_propellerCell_eq hu hv huv j i]
  rw [e 0, e 1, e 2] at h
  linarith

theorem ornsteinUhlenbeck_propellerCell_eq {i j : Fin 3} (hij : i ≠ j) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ornsteinUhlenbeck ρ ((propellerCell u v j).indicator 1) x =
      ornsteinUhlenbeck ρ ((propellerCell u v i).indicator 1) (cellReflection u v i j x) := by
  set R := cellReflection u v i j
  have hind : ∀ z, (propellerCell u v j).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) z =
      (propellerCell u v i).indicator 1 (R z) := by
    intro z
    by_cases hz : z ∈ propellerCell u v j
    · rw [indicator_of_mem hz, indicator_of_mem ((mem_propellerCell_cellReflection hu hv huv
        hij z).2 hz)]
      rfl
    · rw [indicator_of_notMem hz, indicator_of_notMem (fun h ↦ hz
        ((mem_propellerCell_cellReflection hu hv huv hij z).1 h))]
  have hF : Measurable fun g : EuclideanSpace ℝ (Fin n) ↦
      (propellerCell u v i).indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
        (ρ • R x + √(1 - ρ ^ 2) • g) :=
    (measurable_one.indicator (measurableSet_propellerCell u v i)).comp (by fun_prop)
  unfold ornsteinUhlenbeck
  simp_rw [hind, map_add, map_smul]
  have h := integral_map (μ := stdGaussian (EuclideanSpace ℝ (Fin n))) R.continuous.aemeasurable
    (hF.aestronglyMeasurable (μ := (stdGaussian (EuclideanSpace ℝ (Fin n))).map R))
  rw [map_cellReflection_stdGaussian hu hv huv hij] at h
  exact h.symm

theorem moment_propellerCell (j : Fin 3) :
    moment (propellerCell u v j) = (√3 * phi 0 / 2) • propellerPoint u v j := by
  obtain ⟨d1, d2, d3⟩ := dist_propellerPoint hu hv huv
  have hinj := propellerPoint_injective hu hv huv
  have hE : ∑ l : Fin 3, ⟪propellerPoint u v l, moment (propellerCell u v l)⟫ =
      phi 0 / 2 * (3 * √3) := by
    have h := sum_inner_moment_scoreCell hinj
    rw [integral_maxInner_three] at h
    beta_reduce at h
    rw [d1, d2, d3] at h
    rw [show phi 0 / 2 * (3 * √3) = phi 0 / 2 * (√3 + √3 + √3) by ring, ← h]
    rfl
  have ecell : ∀ l, propeller u v (Function.Embedding.refl (Fin 3)) l = propellerCell u v l :=
    fun l ↦ propeller_apply_self u v _ l
  have hF : ∑ l : Fin 3, ‖moment (propellerCell u v l)‖ ^ 2 = 9 / (8 * π) := by
    have h := (propeller_partition_value hu hv huv (Function.Embedding.refl (Fin 3))).2
    simp only [ecell] at h
    exact h
  have hp : ∀ l : Fin 3, ‖propellerPoint u v l‖ ^ 2 = 1 := fun l ↦ by
    rw [norm_propellerPoint hu hv huv l]
    norm_num
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : ∀ l : Fin 3, ‖moment (propellerCell u v l) - (√3 * phi 0 / 2) • propellerPoint u v l‖ ^ 2
      = ‖moment (propellerCell u v l)‖ ^ 2 -
        2 * (√3 * phi 0 / 2) * ⟪propellerPoint u v l, moment (propellerCell u v l)⟫ +
          (√3 * phi 0 / 2) ^ 2 := by
    intro l
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, hp l, real_inner_comm,
      Real.norm_eq_abs, sq_abs]
    ring
  have hsum : ∑ l : Fin 3,
      ‖moment (propellerCell u v l) - (√3 * phi 0 / 2) • propellerPoint u v l‖ ^ 2 = 0 := by
    simp_rw [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hF, hE]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination (-(3 / 4) * phi 0 ^ 2) * h3 - (9 / 4) * phi_zero_sq
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg
    ‖moment (propellerCell u v l) - (√3 * phi 0 / 2) • propellerPoint u v l‖).1 hsum j
    (Finset.mem_univ j)
  have h0 : moment (propellerCell u v j) - (√3 * phi 0 / 2) • propellerPoint u v j = 0 := by
    rw [← norm_eq_zero]
    exact (pow_eq_zero_iff two_ne_zero).1 hz
  exact sub_eq_zero.1 h0

end Orthonormal

end B0172

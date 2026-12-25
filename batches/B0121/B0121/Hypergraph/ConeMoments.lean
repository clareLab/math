module

public import B0121.Statements.Main
public import B0121.Hypergraph.Tail
public import B0049.Median.IntrinsicVolume

@[expose] public section

namespace B0121

open MeasureTheory ProbabilityTheory Real Set B0049
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

def firstMaximizerSet (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) : Set E :=
  {g | (∀ j ∈ S, ⟪x j, g⟫ ≤ ⟪x i, g⟫) ∧ ∀ j ∈ S, j < i → ⟪x j, g⟫ < ⟪x i, g⟫}

omit [FiniteDimensional ℝ E] in
theorem measurableSet_firstMaximizerSet (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) :
    MeasurableSet (firstMaximizerSet S x i) := by
  have h1 : MeasurableSet {g : E | ∀ j ∈ S, ⟪x j, g⟫ ≤ ⟪x i, g⟫} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {g : E | ∀ j ∈ S, j < i → ⟪x j, g⟫ < ⟪x i, g⟫} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  exact h1.inter h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eq_of_mem_firstMaximizerSet {S : Finset (Fin k)} {x : Fin k → E} {i i' : Fin k}
    (hi : i ∈ S) (hi' : i' ∈ S) {g : E} (h : g ∈ firstMaximizerSet S x i)
    (h' : g ∈ firstMaximizerSet S x i') : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have h1 := h'.2 i hi hlt
    have h2 := h.1 i' hi'
    linarith
  · have h1 := h.2 i' hi' hlt
    have h2 := h'.1 i hi
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_mem_firstMaximizerSet {S : Finset (Fin k)} (hS : S.Nonempty) (x : Fin k → E)
    (g : E) : ∃ i ∈ S, g ∈ firstMaximizerSet S x i := by
  classical
  obtain ⟨i0, hi0, hmax⟩ := S.exists_max_image (fun j ↦ ⟪x j, g⟫) hS
  set T := S.filter (fun j ↦ ⟪x j, g⟫ = ⟪x i0, g⟫)
  have hT : T.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, rfl⟩⟩
  have hiT := Finset.mem_filter.1 (T.min'_mem hT)
  refine ⟨T.min' hT, hiT.1, fun j hj ↦ ?_, fun j hj hji ↦ ?_⟩
  · rw [hiT.2]
    exact hmax j hj
  · rcases (hmax j hj).lt_or_eq with hlt | heq
    · rw [hiT.2]
      exact hlt
    · exact absurd (T.min'_le j (Finset.mem_filter.2 ⟨hj, heq⟩)) (not_le.2 hji)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_indicator_firstMaximizerSet {S : Finset (Fin k)} {x : Fin k → E} {i : Fin k}
    (hi : i ∈ S) {g : E} (hg : g ∈ firstMaximizerSet S x i) {F : Type*} [AddCommMonoid F]
    (f : Fin k → E → F) : ∑ j ∈ S, (firstMaximizerSet S x j).indicator (f j) g = f i g := by
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact Set.indicator_of_mem hg _
  · intro j hj hji
    exact Set.indicator_of_notMem (fun h ↦ hji (eq_of_mem_firstMaximizerSet hj hi h hg)) _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem iSup_inner_eq {S : Finset (Fin k)} {x : Fin k → E} {i : Fin k} (hi : i ∈ S) {g : E}
    (hg : g ∈ firstMaximizerSet S x i) : ⨆ j : S, ⟪x j, g⟫ = ⟪x i, g⟫ := by
  have : Nonempty S := ⟨⟨i, hi⟩⟩
  exact le_antisymm (ciSup_le fun j ↦ hg.1 j j.2)
    (le_ciSup_of_le (Set.finite_range _).bddAbove ⟨i, hi⟩ le_rfl)

noncomputable def coneMomentVector (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) : E :=
  √(2 * π) • ∫ g, (firstMaximizerSet S x i).indicator (fun g ↦ g) g ∂stdGaussian E

theorem integrable_indicator_id (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) :
    Integrable ((firstMaximizerSet S x i).indicator (fun g ↦ g)) (stdGaussian E) :=
  (IsGaussian.integrable_id : Integrable (fun g : E ↦ g) (stdGaussian E)).indicator
    (measurableSet_firstMaximizerSet S x i)

theorem integrable_indicator_inner (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) (v : E) :
    Integrable ((firstMaximizerSet S x i).indicator (fun g ↦ ⟪v, g⟫)) (stdGaussian E) :=
  ((IsGaussian.integrable_id : Integrable (fun g : E ↦ g) (stdGaussian E)).const_inner v).indicator
    (measurableSet_firstMaximizerSet S x i)

theorem inner_coneMomentVector (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) (v : E) :
    ⟪v, coneMomentVector S x i⟫ =
      √(2 * π) * ∫ g, (firstMaximizerSet S x i).indicator (fun g ↦ ⟪v, g⟫) g ∂stdGaussian E := by
  rw [coneMomentVector, real_inner_smul_right, ← integral_inner (integrable_indicator_id S x i)]
  congr 2
  ext g
  by_cases hg : g ∈ firstMaximizerSet S x i
  · simp [Set.indicator_of_mem hg]
  · simp [Set.indicator_of_notMem hg]

theorem sum_coneMomentVector {S : Finset (Fin k)} (hS : S.Nonempty) (x : Fin k → E) :
    ∑ i ∈ S, coneMomentVector S x i = 0 := by
  simp only [coneMomentVector]
  rw [← Finset.smul_sum, ← integral_finsetSum _ fun i _ ↦ integrable_indicator_id S x i]
  have e : (fun g ↦ ∑ i ∈ S, (firstMaximizerSet S x i).indicator (fun g ↦ g) g) =
      fun g ↦ g := by
    ext1 g
    obtain ⟨i, hi, hg⟩ := exists_mem_firstMaximizerSet hS x g
    exact sum_indicator_firstMaximizerSet hi hg (fun _ g ↦ g)
  rw [e, integral_id_stdGaussian, smul_zero]

theorem sum_inner_coneMomentVector {S : Finset (Fin k)} (hS : S.Nonempty) (x : Fin k → E) :
    ∑ i ∈ S, ⟪coneMomentVector S x i, x i⟫ = familyIntrinsicVolume S x := by
  have e : ∀ i, ⟪coneMomentVector S x i, x i⟫ = √(2 * π) *
      ∫ g, (firstMaximizerSet S x i).indicator (fun g ↦ ⟪x i, g⟫) g ∂stdGaussian E := fun i ↦ by
    rw [real_inner_comm, inner_coneMomentVector]
  rw [Finset.sum_congr rfl fun i _ ↦ e i]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ integrable_indicator_inner S x i (x i),
    familyIntrinsicVolume]
  congr 2
  ext g
  obtain ⟨i, hi, hg⟩ := exists_mem_firstMaximizerSet hS x g
  rw [sum_indicator_firstMaximizerSet hi hg (fun j g ↦ ⟪x j, g⟫), iSup_inner_eq hi hg]

theorem sum_measureReal_firstMaximizerSet {S : Finset (Fin k)} (hS : S.Nonempty)
    (x : Fin k → E) : ∑ i ∈ S, (stdGaussian E).real (firstMaximizerSet S x i) = 1 := by
  have h : ∀ i ∈ S, (stdGaussian E).real (firstMaximizerSet S x i) =
      ∫ g, (firstMaximizerSet S x i).indicator (fun _ ↦ (1 : ℝ)) g ∂stdGaussian E := by
    intro i _
    rw [integral_indicator_const _ (measurableSet_firstMaximizerSet S x i), smul_eq_mul, mul_one]
  rw [Finset.sum_congr rfl h, ← integral_finsetSum _ fun i _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_firstMaximizerSet S x i)]
  have e : (fun g ↦ ∑ i ∈ S, (firstMaximizerSet S x i).indicator (fun _ ↦ (1 : ℝ)) g) =
      fun _ ↦ 1 := by
    ext1 g
    obtain ⟨i, hi, hg⟩ := exists_mem_firstMaximizerSet hS x g
    exact sum_indicator_firstMaximizerSet hi hg (fun _ _ ↦ (1 : ℝ))
  rw [e, integral_const, smul_eq_mul, mul_one, probReal_univ]

theorem inner_coneMomentVector_le (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) {u : E}
    (hu : ‖u‖ = 1) {t : ℝ} :
    ⟪u, coneMomentVector S x i⟫ ≤
      √(2 * π) * (t * (stdGaussian E).real (firstMaximizerSet S x i) + (phi t - t * tail t)) := by
  rw [inner_coneMomentVector, ← integral_max_inner_sub hu t]
  have hP := measurableSet_firstMaximizerSet S x i
  have hle : ∀ g, (firstMaximizerSet S x i).indicator (fun g ↦ ⟪u, g⟫) g ≤
      (firstMaximizerSet S x i).indicator (fun _ ↦ t) g + max (⟪u, g⟫ - t) 0 := by
    intro g
    by_cases hg : g ∈ firstMaximizerSet S x i
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem hg]
      linarith [le_max_left (⟪u, g⟫ - t) 0]
    · rw [Set.indicator_of_notMem hg, Set.indicator_of_notMem hg, zero_add]
      exact le_max_right _ _
  have h := integral_mono (integrable_indicator_inner S x i u)
    (((integrable_const t).indicator hP).add (integrable_max_inner_sub u t)) hle
  simp only [Pi.add_apply] at h
  rw [integral_add ((integrable_const t).indicator hP) (integrable_max_inner_sub u t),
    integral_indicator_const _ hP, smul_eq_mul, mul_comm ((stdGaussian E).real _) t] at h
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

theorem phi_sub_mul_tail_nonneg (t : ℝ) : 0 ≤ phi t - t * tail t := by
  rw [← integral_max_sub_gaussianReal]
  exact integral_nonneg fun s ↦ le_max_right _ _

theorem norm_coneMomentVector_le_of (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) {t : ℝ}
    (ht : 0 ≤ t) : ‖coneMomentVector S x i‖ ≤
      √(2 * π) * (t * (stdGaussian E).real (firstMaximizerSet S x i) + (phi t - t * tail t)) := by
  set b := coneMomentVector S x i
  rcases eq_or_ne b 0 with hb | hb
  · rw [hb, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (mul_nonneg ht measureReal_nonneg) (phi_sub_mul_tail_nonneg t))
  · have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
    have hu : ‖‖b‖⁻¹ • b‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h := inner_coneMomentVector_le S x i hu (t := t)
    rwa [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hn.ne', one_mul] at h

theorem norm_coneMomentVector_le_one (S : Finset (Fin k)) (x : Fin k → E) (i : Fin k) :
    ‖coneMomentVector S x i‖ ≤ 1 := by
  have h := norm_coneMomentVector_le_of S x i le_rfl
  rwa [zero_mul, zero_mul, zero_add, sub_zero, sqrt_two_pi_mul_phi_zero] at h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem half_perimeter_le (y : Fin 3 → E) (h : ∀ i, ‖y i‖ ≤ 1) :
    (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2 ≤ 3 * (√3 / 2) := by
  have e01 := norm_sub_sq_real (y 0) (y 1)
  have e12 := norm_sub_sq_real (y 1) (y 2)
  have e20 := norm_sub_sq_real (y 2) (y 0)
  have es : ‖y 0 + y 1 + y 2‖ ^ 2 = ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 + ‖y 2‖ ^ 2 +
      2 * ⟪y 0, y 1⟫ + 2 * ⟪y 1, y 2⟫ + 2 * ⟪y 2, y 0⟫ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_comm (y 2) (y 0)]
    ring
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have hn0 := norm_nonneg (y 0)
  have hn1 := norm_nonneg (y 1)
  have hn2 := norm_nonneg (y 2)
  have hsq : ‖y 0 - y 1‖ ^ 2 + ‖y 1 - y 2‖ ^ 2 + ‖y 2 - y 0‖ ^ 2 ≤ 9 := by
    nlinarith [sq_nonneg ‖y 0 + y 1 + y 2‖]
  have hS : (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) ^ 2 ≤ (3 * √3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg (‖y 0 - y 1‖ - ‖y 1 - y 2‖), sq_nonneg (‖y 1 - y 2‖ - ‖y 2 - y 0‖),
      sq_nonneg (‖y 0 - y 1‖ - ‖y 2 - y 0‖)]
  have hT := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hS
  linarith

theorem sum_norm_coneMomentVector_three {S : Finset (Fin k)} (hS : S.card = 3)
    (x : Fin k → E) : ∑ i ∈ S, ‖coneMomentVector S x i‖ ≤ 3 * (√3 / 2) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hS
  set S : Finset (Fin k) := {a, b, c}
  have hSne : S.Nonempty := ⟨a, by simp [S]⟩
  set u : Fin k → E := fun i ↦ ‖coneMomentVector S x i‖⁻¹ • coneMomentVector S x i
  have hu : ∀ i, ‖u i‖ ≤ 1 := by
    intro i
    simp only [u, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖coneMomentVector S x i‖ 0 with h0 | h0
    · rw [h0]
      norm_num
    · rw [inv_mul_cancel₀ h0]
  have hub : ∀ i, ⟪u i, coneMomentVector S x i⟫ = ‖coneMomentVector S x i‖ := by
    intro i
    simp only [u]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖coneMomentVector S x i‖ 0 with h0 | h0
    · rw [h0]
      simp
    · field_simp
  set y : Fin 3 → E := ![u a, u b, u c]
  have hy : ∀ j, ‖y j‖ ≤ 1 := by
    intro j
    fin_cases j <;> simp [y, hu]
  have hpt : ∀ g, ∑ i ∈ S, (firstMaximizerSet S x i).indicator (fun g ↦ ⟪u i, g⟫) g ≤
      supportFun y g := by
    intro g
    obtain ⟨i, hi, hg⟩ := exists_mem_firstMaximizerSet hSne x g
    rw [sum_indicator_firstMaximizerSet hi hg (fun j g ↦ ⟪u j, g⟫)]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact inner_le_supportFun y g 0
    · exact inner_le_supportFun y g 1
    · exact inner_le_supportFun y g 2
  have hint := integral_mono
    (integrable_finsetSum _ fun i _ ↦ integrable_indicator_inner S x i (u i))
    (integrable_supportFun y) hpt
  rw [integral_finsetSum _ fun i _ ↦ integrable_indicator_inner S x i (u i)] at hint
  have hfi := firstIntrinsicVolume_le_three y (id : Fin 3 → Fin 3)
  rw [firstIntrinsicVolume_def] at hfi
  have hsum : ∑ i ∈ S, ‖coneMomentVector S x i‖ = √(2 * π) *
      ∑ i ∈ S, ∫ g, (firstMaximizerSet S x i).indicator (fun g ↦ ⟪u i, g⟫) g ∂stdGaussian E := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hub i, inner_coneMomentVector]
  rw [hsum]
  calc √(2 * π) * ∑ i ∈ S, ∫ g, (firstMaximizerSet S x i).indicator (fun g ↦ ⟪u i, g⟫) g
        ∂stdGaussian E ≤ √(2 * π) * ∫ g, supportFun y g ∂stdGaussian E :=
        mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg _)
    _ ≤ (‖y 0 - y 1‖ + ‖y 1 - y 2‖ + ‖y 2 - y 0‖) / 2 := hfi
    _ ≤ 3 * (√3 / 2) := half_perimeter_le y hy

theorem sum_norm_coneMomentVector_four {S : Finset (Fin k)} (hS : 4 ≤ S.card)
    (x : Fin k → E) : ∑ i ∈ S, ‖coneMomentVector S x i‖ ≤ S.card * (√3 / 2) := by
  have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
  have ht : (0 : ℝ) ≤ 3 / 5 := by norm_num
  have h1 : ∑ i ∈ S, ‖coneMomentVector S x i‖ ≤ ∑ i ∈ S, √(2 * π) *
      (3 / 5 * (stdGaussian E).real (firstMaximizerSet S x i) +
        (phi (3 / 5) - 3 / 5 * tail (3 / 5))) :=
    Finset.sum_le_sum fun i _ ↦ norm_coneMomentVector_le_of S x i ht
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_measureReal_firstMaximizerSet hSne x, Finset.sum_const, nsmul_eq_mul] at h1
  have hr : (4 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hq := tail_three_fifths
  have he := exp_lt_sqrt_three_div_two
  have hp := sqrt_two_pi_mul_phi (3 / 5)
  have hpos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  have e : -(3 / 5 : ℝ) ^ 2 / 2 = -(9 / 50) := by norm_num
  rw [e] at hp
  have h2 : √(2 * π) * (3 / 5 * 1 + S.card * (phi (3 / 5) - 3 / 5 * tail (3 / 5))) =
      √(2 * π) * (3 / 5) * (1 - S.card * tail (3 / 5)) + S.card * (√(2 * π) * phi (3 / 5)) := by
    ring
  rw [h2, hp] at h1
  have h3 : √(2 * π) * (3 / 5) * (1 - S.card * tail (3 / 5)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    nlinarith
  nlinarith

end B0121

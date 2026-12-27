module

public import B0172.Kernel.Formula

@[expose] public section

namespace B0172

open MeasureTheory ProbabilityTheory Set Real
open scoped RealInnerProductSpace

variable {n k : ℕ}

theorem propellerPoint_zero (u v : EuclideanSpace ℝ (Fin n)) :
    propellerPoint u v ((0 : Fin 3) : ℕ) = (1 : ℝ) • u + (0 : ℝ) • v := by
  simp [propellerPoint]

theorem propellerPoint_one (u v : EuclideanSpace ℝ (Fin n)) :
    propellerPoint u v ((1 : Fin 3) : ℕ) = (-1 / 2 : ℝ) • u + (√3 / 2) • v := by
  have h : 2 * π * ((1 : Fin 3) : ℕ) / 3 = π - π / 3 := by
    simp only [Fin.val_one, Nat.cast_one]
    ring
  rw [propellerPoint, h, cos_pi_sub, sin_pi_sub, cos_pi_div_three, sin_pi_div_three]
  norm_num

theorem propellerPoint_two (u v : EuclideanSpace ℝ (Fin n)) :
    propellerPoint u v ((2 : Fin 3) : ℕ) = (-1 / 2 : ℝ) • u + (-(√3 / 2)) • v := by
  have h : 2 * π * ((2 : Fin 3) : ℕ) / 3 = π / 3 + π := by
    simp only [Fin.val_two, Nat.cast_ofNat]
    ring
  rw [propellerPoint, h, cos_add_pi, sin_add_pi, cos_pi_div_three, sin_pi_div_three]
  norm_num

theorem dist_propellerPoint {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) :
    ‖propellerPoint u v ((0 : Fin 3) : ℕ) - propellerPoint u v ((1 : Fin 3) : ℕ)‖ = √3 ∧
      ‖propellerPoint u v ((1 : Fin 3) : ℕ) - propellerPoint u v ((2 : Fin 3) : ℕ)‖ = √3 ∧
      ‖propellerPoint u v ((2 : Fin 3) : ℕ) - propellerPoint u v ((0 : Fin 3) : ℕ)‖ = √3 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : ∀ α β : ℝ, α ^ 2 + β ^ 2 = 3 → ‖α • u + β • v‖ = √3 := by
    intro α β h
    refine (sq_eq_sq₀ (norm_nonneg _) (sqrt_nonneg _)).1 ?_
    rw [norm_sq_smul_add_smul hu hv huv, h, h3]
  rw [propellerPoint_zero, propellerPoint_one, propellerPoint_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (1 : ℝ) • u + (0 : ℝ) • v - ((-1 / 2 : ℝ) • u + (√3 / 2) • v) =
      (3 / 2 : ℝ) • u + (-(√3 / 2)) • v by module]
    exact key _ _ (by nlinarith [h3])
  · rw [show (-1 / 2 : ℝ) • u + (√3 / 2) • v - ((-1 / 2 : ℝ) • u + (-(√3 / 2)) • v) =
      (0 : ℝ) • u + √3 • v by module]
    exact key _ _ (by nlinarith [h3])
  · rw [show (-1 / 2 : ℝ) • u + (-(√3 / 2)) • v - ((1 : ℝ) • u + (0 : ℝ) • v) =
      (-(3 / 2) : ℝ) • u + (-(√3 / 2)) • v by module]
    exact key _ _ (by nlinarith [h3])

theorem norm_propellerPoint {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (j : Fin 3) : ‖propellerPoint u v j‖ = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  fin_cases j
  · rw [show ((⟨0, by norm_num⟩ : Fin 3) : ℕ) = ((0 : Fin 3) : ℕ) from rfl, propellerPoint_zero,
      norm_sq_smul_add_smul hu hv huv]
    norm_num
  · rw [show ((⟨1, by norm_num⟩ : Fin 3) : ℕ) = ((1 : Fin 3) : ℕ) from rfl, propellerPoint_one,
      norm_sq_smul_add_smul hu hv huv]
    nlinarith [h3]
  · rw [show ((⟨2, by norm_num⟩ : Fin 3) : ℕ) = ((2 : Fin 3) : ℕ) from rfl, propellerPoint_two,
      norm_sq_smul_add_smul hu hv huv]
    nlinarith [h3]

theorem propeller_apply_self (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k) (j : Fin 3) :
    propeller u v σ (σ j) =
      scoreCell (fun j : Fin 3 ↦ propellerPoint u v j) Finset.univ j := by
  have hw : ∀ j' : Fin 3, (∑ j'' : Fin 3, if σ j'' = σ j' then propellerPoint u v j'' else 0) =
      propellerPoint u v j' := by
    intro j'
    simp [σ.injective.eq_iff]
  rw [propeller, ite_eq_left ⟨j, rfl⟩]
  ext x
  simp only [mem_scoreCell, Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, hw]
  exact ⟨fun h a _ ↦ h a, fun h a ↦ h a trivial⟩

theorem propeller_apply_of_notMem (u v : EuclideanSpace ℝ (Fin n)) (σ : Fin 3 ↪ Fin k)
    {i : Fin k} (hi : ∀ j, σ j ≠ i) : propeller u v σ i = ∅ := by
  rw [propeller, ite_eq_right]
  rintro ⟨j, hj⟩
  exact hi j hj

theorem propeller_partition_value {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (σ : Fin 3 ↪ Fin k) :
    IsPartition (propeller u v σ) ∧
      ∑ i, ‖moment (propeller u v σ i)‖ ^ 2 = 9 / (8 * π) := by
  set p : Fin 3 → EuclideanSpace ℝ (Fin n) := fun j ↦ propellerPoint u v j
  obtain ⟨d1, d2, d3⟩ := dist_propellerPoint hu hv huv
  have hs : (0 : ℝ) < √3 := by positivity
  have hd : ∀ i j : Fin 3, i ≠ j → 0 < ‖p i - p j‖ := by
    have d1' : ‖p 1 - p 0‖ = √3 := by rw [norm_sub_rev]; exact d1
    have d2' : ‖p 2 - p 1‖ = √3 := by rw [norm_sub_rev]; exact d2
    have d3' : ‖p 0 - p 2‖ = √3 := by rw [norm_sub_rev]; exact d3
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hinj : Function.Injective p := by
    intro i j hij
    by_contra hne
    have := hd i j hne
    rw [hij, sub_self, norm_zero] at this
    exact lt_irrefl 0 this
  have hQ := isPartition_scoreCell hinj
  have hcell := propeller_apply_self u v σ
  have hnot : ∀ i, (∀ j, σ j ≠ i) → propeller u v σ i = ∅ :=
    fun i hi ↦ propeller_apply_of_notMem u v σ hi
  have hsum : ∑ i, ‖moment (propeller u v σ i)‖ ^ 2 =
      ∑ j : Fin 3, ‖moment (scoreCell p Finset.univ j)‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map σ)), Finset.sum_map]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [hcell]
    · intro i _ hi
      have hi' : ∀ j, σ j ≠ i := fun j hj ↦ hi (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
      rw [hnot i hi', moment, Measure.restrict_empty, integral_zero_measure, norm_zero]
      norm_num
  refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · by_cases hi : ∃ j, σ j = i
    · obtain ⟨j, rfl⟩ := hi
      rw [hcell]
      exact measurableSet_scoreCell _ _ _
    · rw [hnot i fun j hj ↦ hi ⟨j, hj⟩]
      exact MeasurableSet.empty
  · filter_upwards [hQ.2] with x hx
    obtain ⟨j, hj, huniq⟩ := hx
    refine ⟨σ j, by show x ∈ propeller u v σ (σ j); rw [hcell]; exact hj, fun i hi ↦ ?_⟩
    change x ∈ propeller u v σ i at hi
    by_cases hi' : ∃ j', σ j' = i
    · obtain ⟨j', rfl⟩ := hi'
      rw [hcell] at hi
      rw [huniq j' hi]
    · rw [hnot i fun j hj ↦ hi' ⟨j, hj⟩] at hi
      exact absurd hi (Set.notMem_empty x)
  rw [hsum]
  set z : Fin 3 → EuclideanSpace ℝ (Fin n) := fun j ↦ moment (scoreCell p Finset.univ j)
  have hφ := phi_pos 0
  have hupper : kernelValue (1 : Matrix (Fin 3) (Fin 3) ℝ) (scoreCell p Finset.univ) ≤
      phi 0 ^ 2 / 4 * (1 / edgeWeight 1 0 1 2 + 1 / edgeWeight 1 1 2 0 +
        1 / edgeWeight 1 2 0 1) := by
    refine three_label_upper 1 (by simp) (by simp) (by simp)
      ?_ ?_ ?_ ?_ hQ
    all_goals simp only [edgeWeight, sixteenAreaSq, sqDist, Matrix.one_apply]
    all_goals norm_num
  have hval : phi 0 ^ 2 / 4 * (1 / edgeWeight 1 0 1 2 + 1 / edgeWeight 1 1 2 0 +
      1 / edgeWeight 1 2 0 1) = 9 / (8 * π) := by
    simp only [edgeWeight, sixteenAreaSq, sqDist, Matrix.one_apply]
    rw [phi_zero_sq]
    norm_num
    ring
  have hkv : kernelValue (1 : Matrix (Fin 3) (Fin 3) ℝ) (scoreCell p Finset.univ) =
      ∑ j, ‖z j‖ ^ 2 := by
    simp only [kernelValue, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, real_inner_self_eq_norm_sq, z]
  have hE : ⟪p 0, z 0⟫ + ⟪p 1, z 1⟫ + ⟪p 2, z 2⟫ = phi 0 / 2 * (3 * √3) := by
    have := sum_inner_moment_scoreCell hinj
    rw [Fin.sum_univ_three, integral_maxInner_three] at this
    rw [this]
    simp only [p, d1, d2, d3]
    ring
  have hle : ∀ j, ⟪p j, z j⟫ ≤ ‖z j‖ := fun j ↦ by
    have := real_inner_le_norm (p j) (z j)
    have hn : ‖p j‖ = 1 := norm_propellerPoint hu hv huv j
    rwa [hn, one_mul] at this
  set s := 2 / (√3 * phi 0) with hs_def
  have hs0 : 0 < s := by positivity
  have e0 := le_half_mul_add ‖z 0‖ one_pos hs0
  have e1 := le_half_mul_add ‖z 1‖ one_pos hs0
  have e2 := le_half_mul_add ‖z 2‖ one_pos hs0
  rw [Fin.sum_univ_three] at hkv ⊢
  have hlow : phi 0 / 2 * (3 * √3) ≤
      (s * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) + 3 / s) / 2 := by
    have := hle 0
    have := hle 1
    have := hle 2
    simp only [mul_one] at e0 e1 e2
    have h3s : 3 / s = 1 / s + 1 / s + 1 / s := by ring
    have hsd : s * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) =
        s * ‖z 0‖ ^ 2 + s * ‖z 1‖ ^ 2 + s * ‖z 2‖ ^ 2 := by ring
    rw [h3s, hsd]
    linarith
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : 0 < √3 * phi 0 := by positivity
  have h' : 3 / s = 3 * (√3 * phi 0) / 2 := by
    rw [hs_def]
    field_simp
  have h'' : s * (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) =
      2 * ((‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) / (√3 * phi 0)) := by
    rw [hs_def]
    field_simp
  rw [h', h''] at hlow
  have hA : phi 0 * 3 * √3 / 4 ≤ (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 + ‖z 2‖ ^ 2) / (√3 * phi 0) := by
    linarith
  rw [le_div_iff₀ hc] at hA
  have hB : phi 0 * 3 * √3 / 4 * (√3 * phi 0) = 9 / 4 * phi 0 ^ 2 := by
    rw [show phi 0 * 3 * √3 / 4 * (√3 * phi 0) = 3 / 4 * phi 0 ^ 2 * √3 ^ 2 by ring, h3]
    ring
  have h9 : 9 / 4 * phi 0 ^ 2 = 9 / (8 * π) := by
    rw [phi_zero_sq]
    ring
  have hup := hupper.trans_eq hval
  rw [hkv] at hup
  linarith

end B0172

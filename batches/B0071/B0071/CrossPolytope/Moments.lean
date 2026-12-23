module

public import B0071.CrossPolytope.Symmetry

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

noncomputable def expectedMaxAbs (N : ℕ) : ℝ := ∫ x, maxAbs x ∂gaussianPi N

theorem integrable_cons_split {N : ℕ} {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f (x 0, Fin.tail x)) (gaussianPi (N + 1))) :
    Integrable f ((gaussianReal 0 1).prod (gaussianPi N)) := by
  rw [← (measurePreserving_cons_split N).map_eq]
  exact (integrable_map_measure hf.aestronglyMeasurable
    (measurePreserving_cons_split N).measurable.aemeasurable).2 hi

theorem integral_cons_split {N : ℕ} {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f (x 0, Fin.tail x)) (gaussianPi (N + 1))) :
    ∫ x, f (x 0, Fin.tail x) ∂gaussianPi (N + 1) =
      ∫ V, ∫ t, f (t, V) ∂gaussianReal 0 1 ∂gaussianPi N := by
  rw [integral_comp_of_measurePreserving (measurePreserving_cons_split N) (g := f)
    hf.aestronglyMeasurable]
  exact integral_prod_symm f (integrable_cons_split hf hi)

theorem integrable_inner_cons_split {N : ℕ} {f : ℝ × (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x ↦ f (x 0, Fin.tail x)) (gaussianPi (N + 1))) :
    Integrable (fun V ↦ ∫ t, f (t, V) ∂gaussianReal 0 1) (gaussianPi N) :=
  (integrable_cons_split hf hi).integral_prod_right

theorem integral_gaussianReal_indicator_Ioi (r : ℝ) (F : ℝ → ℝ) :
    ∫ t, (Ioi r).indicator F t ∂gaussianReal 0 1 = ∫ t in Ioi r, F t * phi t := by
  rw [integral_gaussianReal_eq]
  have e : ∀ t, phi t • (Ioi r).indicator F t = (Ioi r).indicator (fun t ↦ F t * phi t) t :=
    fun t ↦ by
      by_cases ht : t ∈ Ioi r
      · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, mul_comm]
      · rw [indicator_of_notMem ht, indicator_of_notMem ht, smul_zero]
  simp_rw [e]
  rw [integral_indicator measurableSet_Ioi]

theorem mem_cell_zero_iff {k : ℕ} (x : Fin (k + 2) → ℝ) :
    x ∈ cell 0 1 ↔ maxAbs (Fin.tail x) < x 0 := by
  simp only [cell, mem_ofPred_eq, one_mul]
  constructor
  · intro H
    obtain ⟨j, hj⟩ := exists_abs_eq_maxAbs (Fin.tail x)
    rw [← hj]
    exact H j.succ (Fin.succ_ne_zero j)
  · intro H j hj
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
    exact (abs_le_maxAbs (Fin.tail x) j').trans_lt H

theorem maxAbs_eq_of_mem_cell {k : ℕ} {x : Fin (k + 2) → ℝ} (hx : x ∈ cell 0 1) :
    maxAbs x = x 0 := by
  rw [mem_cell_zero_iff] at hx
  have h0 : 0 ≤ x 0 := (maxAbs_nonneg _).trans hx.le
  rw [maxAbs_eq_max, abs_of_nonneg h0, max_eq_left hx.le]

theorem integrable_maxAbs_comp {N : ℕ} {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (j : ℕ)
    (hC : ∀ t, 0 ≤ t → |g t| ≤ C * (1 + t ^ 2) ^ j) (hC0 : 0 ≤ C) :
    Integrable (fun x ↦ g (maxAbs x)) (gaussianPi N) := by
  refine integrable_of_abs_le (hg.comp (measurable_maxAbs N)).aestronglyMeasurable C j
    fun x ↦ (hC _ (maxAbs_nonneg x)).trans ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [maxAbs_sq_le x]) j) hC0

theorem integral_cell_eq {k : ℕ} {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ) (j : ℕ)
    (hC : ∀ t, |g t| ≤ C * (1 + t ^ 2) ^ j) (hC0 : 0 ≤ C) :
    (∫ x, g (maxAbs x) ∂gaussianPi (k + 2)) / (2 * (k + 2)) =
      ∫ U, (∫ t in Ioi (maxAbs U), g t * phi t) ∂gaussianPi (k + 1) := by
  have hi := integrable_maxAbs_comp (N := k + 2) hg C j (fun t _ ↦ hC t) hC0
  rw [← integral_indicator_cell hg hi]
  set f : ℝ × (Fin (k + 1) → ℝ) → ℝ := fun p ↦ (Ioi (maxAbs p.2)).indicator g p.1
  have hf : Measurable f := by
    have hs : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | maxAbs p.2 < p.1} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have e : f = {p : ℝ × (Fin (k + 1) → ℝ) | maxAbs p.2 < p.1}.indicator (fun p ↦ g p.1) := by
      funext p
      simp only [f, indicator_apply, mem_Ioi, mem_ofPred_eq]
    rw [e]
    exact (hg.comp measurable_fst).indicator hs
  have e1 : ∀ x : Fin (k + 2) → ℝ,
      (cell 0 1).indicator (fun x ↦ g (maxAbs x)) x = f (x 0, Fin.tail x) := by
    intro x
    simp only [f]
    by_cases hx : x ∈ cell 0 1
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_cell_zero_iff x).1 hx),
        maxAbs_eq_of_mem_cell hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx ((mem_cell_zero_iff x).2 h))]
  simp_rw [e1]
  rw [integral_cons_split hf ((hi.indicator (measurableSet_cell 0 1)).congr
    (ae_of_all _ fun x ↦ e1 x))]
  simp only [f]
  simp_rw [integral_gaussianReal_indicator_Ioi]

theorem abs_le_one_add_sq (t : ℝ) : |t| ≤ 1 + t ^ 2 := by
  nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]

theorem integral_normalTail_maxAbs (k : ℕ) :
    ∫ U, normalTail (maxAbs U) ∂gaussianPi (k + 1) = 1 / (2 * (k + 2)) := by
  have h := integral_cell_eq (k := k) (g := fun _ ↦ (1 : ℝ)) measurable_const 1 0
    (fun t ↦ by simp) zero_le_one
  calc ∫ U, normalTail (maxAbs U) ∂gaussianPi (k + 1)
      = ∫ U, (∫ t in Ioi (maxAbs U), (fun _ ↦ (1 : ℝ)) t * phi t) ∂gaussianPi (k + 1) := by
        simp only [one_mul]
        rfl
    _ = _ := h.symm
    _ = 1 / (2 * (k + 2)) := by simp

theorem integral_phi_maxAbs (k : ℕ) :
    ∫ U, phi (maxAbs U) ∂gaussianPi (k + 1) = expectedMaxAbs (k + 2) / (2 * (k + 2)) := by
  have h := integral_cell_eq (k := k) (g := fun t ↦ t) measurable_id 1 1
    (fun t ↦ by simpa using abs_le_one_add_sq t) zero_le_one
  calc ∫ U, phi (maxAbs U) ∂gaussianPi (k + 1)
      = ∫ U, (∫ t in Ioi (maxAbs U), (fun t ↦ t) t * phi t) ∂gaussianPi (k + 1) := by
        simp only [integral_Ioi_mul_phi]
    _ = _ := h.symm
    _ = expectedMaxAbs (k + 2) / (2 * (k + 2)) := rfl

theorem phi_le_one (t : ℝ) : phi t ≤ 1 := by
  linarith [phi_le t, phi_zero_lt_half]

theorem integrable_phi_maxAbs (N : ℕ) :
    Integrable (fun U : Fin N → ℝ ↦ phi (maxAbs U)) (gaussianPi N) :=
  (integrable_const 1).mono' (by fun_prop) (ae_of_all _ fun U ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (phi_nonneg _)]; exact phi_le_one _)

theorem integrable_normalTail_maxAbs (N : ℕ) :
    Integrable (fun U : Fin N → ℝ ↦ normalTail (maxAbs U)) (gaussianPi N) :=
  (integrable_const 1).mono' (by fun_prop) (ae_of_all _ fun U ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (normalTail_nonneg _)]; exact normalTail_le_one _)

theorem sub_sq_le (t m : ℝ) : (t - m) ^ 2 ≤ 2 * (1 + m ^ 2) * (1 + t ^ 2) := by
  nlinarith [sq_nonneg (t + m), sq_nonneg (m * t)]

theorem integral_phi_maxAbs_mul_sub_sq (k : ℕ) :
    ∫ U, phi (maxAbs U) * (maxAbs U - expectedMaxAbs (k + 2)) ^ 2 ∂gaussianPi (k + 1) =
      (∫ x, maxAbs x * (maxAbs x - expectedMaxAbs (k + 2)) ^ 2 ∂gaussianPi (k + 2)) /
        (2 * (k + 2)) := by
  set m := expectedMaxAbs (k + 2)
  have hb : ∀ t, |t * (t - m) ^ 2| ≤ 2 * (1 + m ^ 2) * (1 + t ^ 2) ^ 2 := fun t ↦ by
    calc |t * (t - m) ^ 2| = |t| * (t - m) ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg (t - m))]
      _ ≤ (1 + t ^ 2) * (2 * (1 + m ^ 2) * (1 + t ^ 2)) :=
        mul_le_mul (abs_le_one_add_sq t) (sub_sq_le t m) (sq_nonneg _) (by positivity)
      _ = 2 * (1 + m ^ 2) * (1 + t ^ 2) ^ 2 := by ring
  have h := integral_cell_eq (k := k) (g := fun t ↦ t * (t - m) ^ 2) (by fun_prop)
    (2 * (1 + m ^ 2)) 2 hb (by positivity)
  beta_reduce at h
  have e : ∀ U : Fin (k + 1) → ℝ, ∫ t in Ioi (maxAbs U), t * (t - m) ^ 2 * phi t =
      phi (maxAbs U) * (maxAbs U - m) ^ 2 +
        2 * (phi (maxAbs U) - m * normalTail (maxAbs U)) := fun U ↦ by
    rw [integral_Ioi_mul_sub_sq_mul_phi, integral_Ioi_sub_mul_phi]
    ring
  simp_rw [e] at h
  have hI1 : Integrable (fun U ↦ phi (maxAbs U) * (maxAbs U - m) ^ 2) (gaussianPi (k + 1)) :=
    integrable_maxAbs_comp (g := fun t ↦ phi t * (t - m) ^ 2) (by fun_prop) (2 * (1 + m ^ 2)) 1
      (fun t _ ↦ by
        rw [abs_mul, abs_of_nonneg (phi_nonneg t), abs_of_nonneg (sq_nonneg _), pow_one]
        nlinarith [phi_le_one t, phi_nonneg t, sub_sq_le t m, sq_nonneg (t - m)])
      (by positivity)
  have hI2 := integrable_phi_maxAbs (k + 1)
  have hI3 := integrable_normalTail_maxAbs (k + 1)
  have hI5 : Integrable (fun U ↦ m * normalTail (maxAbs U)) (gaussianPi (k + 1)) :=
    hI3.const_mul m
  have hI4 : Integrable (fun U ↦ 2 * (phi (maxAbs U) - m * normalTail (maxAbs U)))
      (gaussianPi (k + 1)) := (hI2.sub hI5).const_mul 2
  rw [integral_add hI1 hI4, integral_const_mul, integral_sub hI2 hI5, integral_const_mul,
    integral_phi_maxAbs, integral_normalTail_maxAbs] at h
  rw [h]
  ring

theorem maxAbs_flip {N : ℕ} (i : Fin N) (U : Fin N → ℝ) :
    maxAbs (fun l ↦ (if l = i then -1 else 1) * U l) = maxAbs U :=
  maxAbs_signedPerm (Equiv.refl _) _ (fun l ↦ by split_ifs <;> simp) U

theorem integral_eq_zero_of_odd {N : ℕ} (i : Fin N) {f : (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (hodd : ∀ U, f (fun l ↦ (if l = i then -1 else 1) * U l) = -f U) :
    ∫ U, f U ∂gaussianPi N = 0 := by
  have hT := measurePreserving_signedPerm (Equiv.refl _)
    (fun l ↦ if l = i then (-1 : ℝ) else 1) (fun l ↦ by split_ifs <;> simp)
  have h := integral_comp_of_measurePreserving hT hf.aestronglyMeasurable
  simp only [Equiv.refl_apply, hodd, integral_neg] at h
  linarith

theorem integral_mul_coord_eq_zero {N : ℕ} (j : Fin N) {F : ℝ → ℝ} (hF : Measurable F) :
    ∫ U, F (maxAbs U) * U j ∂gaussianPi N = 0 :=
  integral_eq_zero_of_odd j (by fun_prop) fun U ↦ by
    rw [maxAbs_flip]
    simp

theorem integral_mul_coord_mul_coord_eq_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) {F : ℝ → ℝ}
    (hF : Measurable F) : ∫ U, F (maxAbs U) * (U i * U j) ∂gaussianPi N = 0 :=
  integral_eq_zero_of_odd i (by fun_prop) fun U ↦ by
    rw [maxAbs_flip]
    simp [hij.symm]

theorem integral_neg_of_forall_neg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (h : ∀ x, f x < 0) :
    ∫ x, f x ∂μ < 0 := by
  have h2 : 0 < ∫ x, -f x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (neg_pos.2 (h x)).le) hf.neg]
    have : Function.support (fun x ↦ -f x) = univ := by
      ext x
      simp [(h x).ne]
    rw [this]
    simp
  rw [integral_neg] at h2
  linarith

theorem integral_phi_maxAbs_mul_sq_sub_one_zero (k : ℕ) :
    ∫ U, phi (maxAbs U) * (U 0 ^ 2 - 1) ∂gaussianPi (k + 1) < 0 := by
  set f : ℝ × (Fin k → ℝ) → ℝ := fun p ↦ phi (max |p.1| (maxAbs p.2)) * (p.1 ^ 2 - 1)
  have hf : Measurable f := by fun_prop
  have e : ∀ U : Fin (k + 1) → ℝ, phi (maxAbs U) * (U 0 ^ 2 - 1) = f (U 0, Fin.tail U) :=
    fun U ↦ by simp only [f, maxAbs_eq_max]
  have hi : Integrable (fun U : Fin (k + 1) → ℝ ↦ f (U 0, Fin.tail U)) (gaussianPi (k + 1)) := by
    refine integrable_of_abs_le
      (hf.comp (measurePreserving_cons_split k).measurable).aestronglyMeasurable 1 1 fun U ↦ ?_
    rw [← e, abs_mul, abs_of_nonneg (phi_nonneg _), pow_one, one_mul]
    have h1 : |U 0 ^ 2 - 1| ≤ U 0 ^ 2 + 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (U 0)]
    have h2 : U 0 ^ 2 ≤ ∑ i, U i ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (U j)) (Finset.mem_univ 0)
    have h3 := phi_le_one (maxAbs U)
    nlinarith [phi_nonneg (maxAbs U), abs_nonneg (U 0 ^ 2 - 1)]
  simp_rw [e]
  rw [integral_cons_split hf hi]
  refine integral_neg_of_forall_neg (integrable_inner_cons_split hf hi) fun V ↦ ?_
  exact integral_phi_max_abs_mul_sq_sub_one_neg (maxAbs_nonneg V)

theorem integral_maxAbs_coord_eq {k : ℕ} (j : Fin (k + 1)) {F : ℝ → ℝ → ℝ}
    (hF : Measurable fun p : ℝ × ℝ ↦ F p.1 p.2) :
    ∫ U, F (maxAbs U) (U j) ∂gaussianPi (k + 1) = ∫ U, F (maxAbs U) (U 0) ∂gaussianPi (k + 1) := by
  have hT := measurePreserving_signedPerm (Equiv.swap 0 j) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ Or.inl rfl)
  have h := integral_comp_of_measurePreserving hT
    (g := fun U : Fin (k + 1) → ℝ ↦ F (maxAbs U) (U 0))
    (hF.comp ((measurable_maxAbs _).prodMk (measurable_pi_apply 0))).aestronglyMeasurable
  calc ∫ U, F (maxAbs U) (U j) ∂gaussianPi (k + 1)
      = ∫ x, (fun U : Fin (k + 1) → ℝ ↦ F (maxAbs U) (U 0))
          (fun i ↦ 1 * x (Equiv.swap 0 j i)) ∂gaussianPi (k + 1) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        beta_reduce
        rw [maxAbs_signedPerm _ _ (fun _ ↦ Or.inl rfl) x, one_mul, Equiv.swap_apply_left]
    _ = _ := h

theorem integral_phi_maxAbs_mul_sq_sub_one_neg (k : ℕ) (j : Fin (k + 1)) :
    ∫ U, phi (maxAbs U) * (U j ^ 2 - 1) ∂gaussianPi (k + 1) < 0 :=
  (integral_maxAbs_coord_eq j (F := fun r t ↦ phi r * (t ^ 2 - 1)) (by fun_prop)).trans_lt
    (integral_phi_maxAbs_mul_sq_sub_one_zero k)

theorem two_mul_phi_zero_le_expectedMaxAbs (k : ℕ) :
    2 * phi 0 ≤ expectedMaxAbs (k + 2) := by
  have hi : Integrable (fun x : Fin (k + 2) → ℝ ↦ maxAbs x) (gaussianPi (k + 2)) :=
    integrable_maxAbs_comp (g := fun t ↦ t) measurable_id 1 1
      (fun t _ ↦ by simpa using abs_le_one_add_sq t) zero_le_one
  have ha : Integrable (fun x : Fin (k + 2) → ℝ ↦ |x 0|) (gaussianPi (k + 2)) :=
    integrable_of_abs_le
      (continuous_abs.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable
      1 1 fun x ↦ by
      rw [abs_abs, pow_one, one_mul]
      have := Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ (0 : Fin (k + 2)))
      linarith [abs_le_one_add_sq (x 0)]
  have h := integral_mono ha hi fun x ↦ abs_le_maxAbs x 0
  rw [integral_comp_of_measurePreserving (measurePreserving_eval_gaussianPi 0)
    (g := fun t ↦ |t|) continuous_abs.aestronglyMeasurable, integral_abs_gaussianReal] at h
  exact h

theorem expectedMaxAbs_pos (k : ℕ) : 0 < expectedMaxAbs (k + 2) :=
  lt_of_lt_of_le (by linarith [phi_pos 0]) (two_mul_phi_zero_le_expectedMaxAbs k)

end B0071

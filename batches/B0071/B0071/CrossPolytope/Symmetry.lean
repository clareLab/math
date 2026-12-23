module

public import B0071.Distortion.Reduction

@[expose] public section

namespace B0071

open MeasureTheory ProbabilityTheory Real Set Filter Topology

def cell {N : ℕ} (i : Fin N) (σ : ℝ) : Set (Fin N → ℝ) := {x | ∀ j ≠ i, |x j| < σ * x i}

theorem measurableSet_cell {N : ℕ} (i : Fin N) (σ : ℝ) : MeasurableSet (cell i σ) := by
  have e : cell i σ = ⋂ j ∈ {j | j ≠ i}, {x : Fin N → ℝ | |x j| < σ * x i} := by
    ext x
    simp [cell]
  rw [e]
  exact MeasurableSet.biInter (to_countable _) fun j _ ↦
    measurableSet_lt (by fun_prop) (by fun_prop)

theorem sign_mul_le_abs {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1) : σ * t ≤ |t| := by
  rcases hσ with rfl | rfl
  · simpa using le_abs_self t
  · simpa using neg_le_abs t

theorem eq_of_mem_cell {N : ℕ} (hN : 2 ≤ N) {x : Fin N → ℝ} {i i' : Fin N} {σ σ' : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (hx : x ∈ cell i σ) (hx' : x ∈ cell i' σ') :
    i = i' ∧ σ = σ' := by
  by_cases hi : i = i'
  · subst hi
    refine ⟨rfl, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h ↦ by rw [h0] at h; simp [Fin.ext_iff] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ h0 h.symm⟩
    have h1 := hx j hj
    have h2 := hx' j hj
    have h3 := abs_nonneg (x j)
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · rfl
    · linarith
    · linarith
    · rfl
  · have h1 := hx i' (Ne.symm hi)
    have h2 := hx' i hi
    have h3 := sign_mul_le_abs (t := x i) hσ
    have h4 := sign_mul_le_abs (t := x i') hσ'
    linarith

theorem ae_ne_of_ne (N : ℕ) :
    ∀ᵐ x ∂gaussianPi (N + 1), ∀ i j : Fin (N + 1), i ≠ j → x i ≠ x j ∧ x i ≠ -x j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact ae_of_all _ fun x h ↦ absurd hij h
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (gaussianPi_eq_mul_eq_zero hij 1),
      measure_eq_zero_iff_ae_notMem.1 (gaussianPi_eq_mul_eq_zero hij (-1))] with x h1 h2 _
    simp only [one_mul, neg_one_mul] at h1 h2
    exact ⟨h1, h2⟩

theorem exists_mem_cell {N : ℕ} {x : Fin (N + 1) → ℝ}
    (hx : ∀ i j : Fin (N + 1), i ≠ j → x i ≠ x j ∧ x i ≠ -x j) :
    ∃ i, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x ∈ cell i σ := by
  obtain ⟨i, hi⟩ := exists_abs_eq_maxAbs x
  refine ⟨i, if 0 ≤ x i then 1 else -1, by split_ifs <;> simp, fun j hj ↦ ?_⟩
  have h1 : |x j| ≤ |x i| := hi ▸ abs_le_maxAbs x j
  have h2 : |x j| ≠ |x i| := by
    intro he
    rcases abs_eq_abs.1 he with h | h
    · exact (hx j i hj).1 h
    · exact (hx j i hj).2 h
  have h3 : (if 0 ≤ x i then (1 : ℝ) else -1) * x i = |x i| := by
    split_ifs with hs
    · rw [one_mul, abs_of_nonneg hs]
    · rw [abs_of_neg (not_le.1 hs)]
      ring
  rw [h3]
  exact lt_of_le_of_ne h1 h2

theorem sum_indicator_cell {k : ℕ} {x : Fin (k + 2) → ℝ}
    (hx : ∀ i j : Fin (k + 2), i ≠ j → x i ≠ x j ∧ x i ≠ -x j) (f : (Fin (k + 2) → ℝ) → ℝ) :
    ∑ i, ((cell i 1).indicator f x + (cell i (-1)).indicator f x) = f x := by
  obtain ⟨i₀, σ₀, hσ₀, hx₀⟩ := exists_mem_cell hx
  have hnot : ∀ i σ, (σ = 1 ∨ σ = -1) → ¬ (i = i₀ ∧ σ = σ₀) → x ∉ cell i σ :=
    fun i σ hσ hne hmem ↦ hne (eq_of_mem_cell (by omega) hσ hσ₀ hmem hx₀)
  rw [Finset.sum_eq_single i₀]
  · rcases hσ₀ with rfl | rfl
    · rw [indicator_of_mem hx₀, indicator_of_notMem (hnot i₀ (-1) (Or.inr rfl)
        (fun h ↦ by linarith [h.2])), add_zero]
    · rw [indicator_of_mem hx₀, indicator_of_notMem (hnot i₀ 1 (Or.inl rfl)
        (fun h ↦ by linarith [h.2])), zero_add]
  · intro i _ hi
    rw [indicator_of_notMem (hnot i 1 (Or.inl rfl) (fun h ↦ hi h.1)),
      indicator_of_notMem (hnot i (-1) (Or.inr rfl) (fun h ↦ hi h.1)), add_zero]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

theorem maxAbs_signedPerm {N : ℕ} (q : Equiv.Perm (Fin N)) (ε : Fin N → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (x : Fin N → ℝ) :
    maxAbs (fun i ↦ ε i * x (q i)) = maxAbs x := by
  unfold maxAbs
  have e : ∀ i, |ε i * x (q i)| = |x (q i)| := fun i ↦ by
    rcases hε i with h | h <;> simp [h]
  simp_rw [e]
  exact q.surjective.iSup_comp (fun i ↦ |x i|)

theorem integral_indicator_cell_eq {k : ℕ} (i : Fin (k + 2)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ x, (cell i σ).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) =
      ∫ x, (cell 0 1).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) := by
  set q := Equiv.swap (0 : Fin (k + 2)) i
  set ε : Fin (k + 2) → ℝ := fun j ↦ if j = 0 then σ else 1
  have hε : ∀ j, ε j = 1 ∨ ε j = -1 := fun j ↦ by
    simp only [ε]
    split_ifs
    · exact hσ
    · exact Or.inl rfl
  have hT := measurePreserving_signedPerm q ε hε
  have hmem : ∀ x : Fin (k + 2) → ℝ, (fun j ↦ ε j * x (q j)) ∈ cell 0 1 ↔ x ∈ cell i σ := by
    intro x
    have hq0 : q 0 = i := Equiv.swap_apply_left 0 i
    have hqq : ∀ l, q (q l) = l := Equiv.swap_apply_self 0 i
    have hε0 : ε 0 = σ := by simp [ε]
    have hεj : ∀ j, j ≠ 0 → ε j = 1 := fun j hj ↦ by simp [ε, hj]
    simp only [cell, mem_ofPred_eq, one_mul, hε0, hq0]
    constructor
    · intro H l hl
      have hl' : q l ≠ 0 := fun h ↦ hl (by rw [← hqq l, h, hq0])
      have := H (q l) hl'
      rwa [hεj _ hl', one_mul, hqq] at this
    · intro H j hj
      have hj' : q j ≠ i := fun h ↦ hj (by rw [← hqq j, h, ← hq0, hqq])
      rw [hεj j hj, one_mul]
      exact H (q j) hj'
  rw [← integral_comp_of_measurePreserving hT (g := (cell 0 1).indicator fun x ↦ g (maxAbs x))
    ((hg.comp (measurable_maxAbs _)).indicator (measurableSet_cell 0 1)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  beta_reduce
  by_cases hx : x ∈ cell i σ
  · rw [indicator_of_mem hx, indicator_of_mem ((hmem x).2 hx)]
    exact congrArg g (maxAbs_signedPerm q ε hε x).symm
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx ((hmem x).1 h))]

theorem integral_indicator_cell {k : ℕ} {g : ℝ → ℝ} (hg : Measurable g)
    (hi : Integrable (fun x ↦ g (maxAbs x)) (gaussianPi (k + 2))) :
    ∫ x, (cell 0 1).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) =
      (∫ x, g (maxAbs x) ∂gaussianPi (k + 2)) / (2 * (k + 2)) := by
  have hint : ∀ (i : Fin (k + 2)) (σ : ℝ),
      Integrable ((cell i σ).indicator fun x ↦ g (maxAbs x)) (gaussianPi (k + 2)) :=
    fun i σ ↦ hi.indicator (measurableSet_cell i σ)
  have h1 : ∫ x, g (maxAbs x) ∂gaussianPi (k + 2) =
      ∫ x, ∑ i, ((cell i 1).indicator (fun x ↦ g (maxAbs x)) x +
        (cell i (-1)).indicator (fun x ↦ g (maxAbs x)) x) ∂gaussianPi (k + 2) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_of_ne (k + 1)] with x hx
    exact (sum_indicator_cell hx (fun x ↦ g (maxAbs x))).symm
  have h2 : ∫ x, ∑ i, ((cell i 1).indicator (fun x ↦ g (maxAbs x)) x +
        (cell i (-1)).indicator (fun x ↦ g (maxAbs x)) x) ∂gaussianPi (k + 2) =
      ∑ i : Fin (k + 2), (∫ x, (cell i 1).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) +
        ∫ x, (cell i (-1)).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2)) := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ ↦ integral_add (hint i 1) (hint i (-1))
    · intro i _
      exact (hint i 1).add (hint i (-1))
  have e1 : ∀ i : Fin (k + 2),
      ∫ x, (cell i 1).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) =
        ∫ x, (cell 0 1).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) :=
    fun i ↦ integral_indicator_cell_eq i (Or.inl rfl) hg
  have e2 : ∀ i : Fin (k + 2),
      ∫ x, (cell i (-1)).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) =
        ∫ x, (cell 0 1).indicator (fun x ↦ g (maxAbs x)) x ∂gaussianPi (k + 2) :=
    fun i ↦ integral_indicator_cell_eq i (Or.inr rfl) hg
  rw [h1, h2]
  simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

end B0071

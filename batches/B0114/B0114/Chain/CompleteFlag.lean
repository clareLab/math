module

public import B0114.Chain.Coordinate
public import Mathlib.Probability.Distributions.Gaussian.Basic

@[expose] public section

namespace B0114

open MeasureTheory ProbabilityTheory

noncomputable def partialSum {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) (d : Fin (k + 1)) :
    ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => l.val < d.val), (x l - (∑ i, x i) / (k + 1))

theorem partialSum_zero {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) : partialSum x 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ {k : ℕ} (x : EuclideanSpace ℝ (Fin (k + 1))) (e : Fin (k + 1)) :
    partialSum x (e + 1) = partialSum x e + (x e - (∑ i, x i) / (k + 1)) := by
  by_cases he : e = Fin.last k
  · subst he
    rw [Fin.last_add_one, partialSum_zero]
    have hfil : (Finset.univ.filter fun l : Fin (k + 1) => l.val < (Fin.last k).val) =
        Finset.univ.erase (Fin.last k) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true, Fin.val_last]
      constructor
      · intro hl he
        rw [he, Fin.val_last] at hl
        exact lt_irrefl _ hl
      · intro hl
        exact Fin.val_lt_last hl
    have hz := sum_sub_mean_eq_zero (n := k + 1) (Nat.succ_ne_zero k) x
    push_cast at hz
    rw [partialSum, hfil, Finset.sum_erase_eq_sub (Finset.mem_univ _), hz]
    ring
  · have hlt : e < Fin.last k := lt_of_le_of_ne (Fin.le_last e) he
    have hval : (e + 1).val = e.val + 1 := Fin.val_add_one_of_lt hlt
    have hfil : (Finset.univ.filter fun l : Fin (k + 1) => l.val < (e + 1).val) =
        insert e (Finset.univ.filter fun l : Fin (k + 1) => l.val < e.val) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hval]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (rfl | h)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt h
    rw [partialSum, hfil, Finset.sum_insert (by simp), partialSum, add_comm]

noncomputable def cyclicShift {k : ℕ} (c : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.addRight c).symm

theorem cyclicShift_apply {k : ℕ} (c : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin (k + 1)))
    (l : Fin (k + 1)) : cyclicShift c x l = x (l + c) := rfl

theorem partialSum_cyclicShift {k : ℕ} (c : Fin (k + 1)) (x : EuclideanSpace ℝ (Fin (k + 1)))
    (d : Fin (k + 1)) :
    partialSum (cyclicShift c x) d = partialSum x (d + c) - partialSum x c := by
  have hmean : ∑ i, cyclicShift c x i = ∑ i, x i := by
    simp only [cyclicShift_apply]
    exact Equiv.sum_comp (Equiv.addRight c) fun i => x i
  have key : ∀ j (hj : j < k + 1), partialSum (cyclicShift c x) ⟨j, hj⟩ =
      partialSum x (⟨j, hj⟩ + c) - partialSum x c := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : (⟨0, hj⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, partialSum_zero, zero_add, sub_self]
    | succ j ih =>
      intro hj
      have hj' : j < k + 1 := Nat.lt_of_succ_lt hj
      have hs : (⟨j + 1, hj⟩ : Fin (k + 1)) = ⟨j, hj'⟩ + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt]
        exact Fin.lt_def.mpr (by simp only [Fin.val_last]; omega)
      rw [hs, partialSum_succ, ih hj', hmean, cyclicShift_apply, add_right_comm,
        partialSum_succ x (⟨j, hj'⟩ + c)]
      ring
  exact key d.val d.isLt

def strictMinSet {k : ℕ} (c : Fin (k + 1)) : Set (EuclideanSpace ℝ (Fin (k + 1))) :=
  {x | ∀ d, d ≠ c → partialSum x c < partialSum x d}

theorem preimage_cyclicShift_strictMinSet {k : ℕ} (c : Fin (k + 1)) :
    cyclicShift c ⁻¹' strictMinSet 0 = strictMinSet c := by
  ext x
  simp only [Set.mem_preimage, strictMinSet, Set.mem_ofPred_eq, partialSum_cyclicShift,
    zero_add, sub_self, sub_pos]
  constructor
  · intro h d hd
    have := h (d - c) (fun h' => hd (sub_eq_zero.mp h'))
    rwa [sub_add_cancel] at this
  · intro h d hd
    exact h (d + c) fun h' => hd (by simpa using congrArg (· - c) h')

theorem strictMinSet_zero_eq {k : ℕ} :
    strictMinSet (0 : Fin (k + 1)) =
      chainSet (k + 1) (Finset.Icc 1 (k + 1 - 1)) fun a =>
        Finset.univ.filter fun l : Fin (k + 1) => l.val < a := by
  ext x
  simp only [strictMinSet, chainSet, Set.mem_ofPred_eq, partialSum_zero, Finset.mem_Icc,
    Nat.add_sub_cancel]
  constructor
  · intro h a ha
    have hlt : a < k + 1 := by omega
    have := h ⟨a, hlt⟩ (fun h' => by
      have := congrArg Fin.val h'
      simp at this
      omega)
    simpa [partialSum] using this
  · intro h d hd
    have hd1 : 1 ≤ d.val := by
      rcases Nat.eq_zero_or_pos d.val with h0 | h0
      · exact absurd (Fin.ext h0) hd
      · exact h0
    have := h d.val ⟨hd1, by omega⟩
    simpa [partialSum] using this

theorem isOpen_strictMinSet {k : ℕ} (c : Fin (k + 1)) : IsOpen (strictMinSet c) := by
  rw [← preimage_cyclicShift_strictMinSet, strictMinSet_zero_eq]
  exact (isOpen_chainSet _ _ _).preimage (cyclicShift c).continuous

noncomputable def partialSumFunctional {k : ℕ} (d : Fin (k + 1)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (k + 1) => l.val < d.val),
    (EuclideanSpace.proj l - ((k : ℝ) + 1)⁻¹ • ∑ i, EuclideanSpace.proj i)

theorem partialSumFunctional_apply {k : ℕ} (d : Fin (k + 1))
    (x : EuclideanSpace ℝ (Fin (k + 1))) : partialSumFunctional d x = partialSum x d := by
  simp [partialSumFunctional, partialSum, div_eq_inv_mul]

theorem partialSum_single {k : ℕ} (j d : Fin (k + 1)) :
    partialSum (EuclideanSpace.single j (1 : ℝ)) d =
      (if j.val < d.val then 1 else 0) - d.val / ((k : ℝ) + 1) := by
  have hcard : (Finset.univ.filter fun l : Fin (k + 1) => l.val < d.val).card = d.val := by
    have : (Finset.univ.filter fun l : Fin (k + 1) => l.val < d.val) = Finset.Iio d := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact Fin.lt_def.symm
    rw [this, Fin.card_Iio]
  have hsum : ∑ i, (EuclideanSpace.single j (1 : ℝ)) i = 1 := by
    simp [PiLp.single_apply]
  rw [partialSum, hsum, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  simp only [PiLp.single_apply, Finset.sum_ite_eq',
    Finset.mem_filter, Finset.mem_univ, true_and]
  ring

theorem measure_partialSum_eq {k : ℕ} (d d' : Fin (k + 1)) (hdd : d ≠ d') :
    stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))
      {x | partialSum x d = partialSum x d'} = 0 := by
  set L := partialSumFunctional d - partialSumFunctional d'
  have hL : ∀ x, L x = partialSum x d - partialSum x d' := fun x => by
    simp [L, partialSumFunctional_apply]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hne : L ≠ 0 := by
    intro h0
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hdd) with hlt | hlt
    · have := congrArg (fun F => F (EuclideanSpace.single d (1 : ℝ))) h0
      simp only [hL, zero_apply, partialSum_single, lt_irrefl, ite_false,
        hlt, ite_true] at this
      have h2 : ((d'.val : ℝ) - d.val) < (k : ℝ) + 1 := by
        have := d'.isLt
        have h3 : (d'.val : ℝ) < k + 1 := by exact_mod_cast this
        have h4 : (0 : ℝ) ≤ d.val := Nat.cast_nonneg _
        linarith
      field_simp at this
      linarith
    · have := congrArg (fun F => F (EuclideanSpace.single d' (1 : ℝ))) h0
      simp only [hL, zero_apply, partialSum_single, lt_irrefl, ite_false,
        hlt, ite_true] at this
      have h2 : ((d.val : ℝ) - d'.val) < (k : ℝ) + 1 := by
        have := d.isLt
        have h3 : (d.val : ℝ) < k + 1 := by exact_mod_cast this
        have h4 : (0 : ℝ) ≤ d'.val := Nat.cast_nonneg _
        linarith
      field_simp at this
      linarith
  have hv : (Var[L; stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))]).toNNReal ≠ 0 := by
    rw [variance_dual_stdGaussian]
    exact (Real.toNNReal_pos.mpr (pow_pos (norm_pos_iff.mpr hne) 2)).ne'
  have hset : {x | partialSum x d = partialSum x d'} = L ⁻¹' {0} := by
    ext x
    simp [hL, sub_eq_zero]
  rw [hset, ← Measure.map_apply L.continuous.measurable (measurableSet_singleton 0),
    IsGaussian.map_eq_gaussianReal L]
  have := nullSingletonClass_gaussianReal
    (μ := ∫ x, L x ∂(stdGaussian (EuclideanSpace ℝ (Fin (k + 1))))) hv
  exact measure_singleton 0

theorem measure_strictMinSet {k : ℕ} (c : Fin (k + 1)) :
    stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) (strictMinSet c) =
      stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) (strictMinSet 0) := by
  rw [← preimage_cyclicShift_strictMinSet c,
    ← Measure.map_apply (cyclicShift c).continuous.measurable
      (isOpen_strictMinSet 0).measurableSet, stdGaussian_map]

theorem measure_iUnion_strictMinSet (k : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) (⋃ c, strictMinSet c) = 1 := by
  set N := ⋃ p : Fin (k + 1) × Fin (k + 1),
    {x : EuclideanSpace ℝ (Fin (k + 1)) | p.1 ≠ p.2 ∧ partialSum x p.1 = partialSum x p.2}
  have hN : stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) N = 0 := by
    refine measure_iUnion_null fun p => ?_
    by_cases hp : p.1 = p.2
    · have : {x : EuclideanSpace ℝ (Fin (k + 1)) |
          p.1 ≠ p.2 ∧ partialSum x p.1 = partialSum x p.2} = ∅ := by
        ext x
        simp [hp]
      rw [this, measure_empty]
    · exact measure_mono_null (fun x hx => hx.2) (measure_partialSum_eq p.1 p.2 hp)
  have hcover : Nᶜ ⊆ ⋃ c, strictMinSet c := by
    intro x hx
    have hx' : ∀ a b : Fin (k + 1), a ≠ b → partialSum x a ≠ partialSum x b :=
      fun a b hab h => hx (Set.mem_iUnion.mpr ⟨(a, b), hab, h⟩)
    obtain ⟨c, -, hc⟩ := Finset.exists_min_image Finset.univ (partialSum x)
      Finset.univ_nonempty
    exact Set.mem_iUnion.mpr ⟨c, fun d hd =>
      lt_of_le_of_ne (hc d (Finset.mem_univ d)) (hx' c d (Ne.symm hd))⟩
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal) = stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) Set.univ :=
        measure_univ.symm
    _ = stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) Nᶜ :=
        (measure_congr (ae_eq_univ.mpr (by rwa [compl_compl]))).symm
    _ ≤ _ := measure_mono hcover

theorem completeFlagProbability :
    ∀ n : ℕ, 2 ≤ n → centeredSumProbability n (Finset.Icc 1 (n - 1)) = 1 / n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun c : Fin (k + 1) => strictMinSet c) := by
    intro c c' hcc
    show Disjoint (strictMinSet c) (strictMinSet c')
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    exact lt_asymm (hx c' (Ne.symm hcc)) (hx' c hcc)
  have hunion := measure_iUnion_strictMinSet k
  rw [measure_iUnion hdisj fun c => (isOpen_strictMinSet c).measurableSet, tsum_fintype] at hunion
  simp only [measure_strictMinSet, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hunion
  have hS : stdGaussian (EuclideanSpace ℝ (Fin (k + 1))) (strictMinSet 0) =
      ((k + 1 : ℕ) : ENNReal)⁻¹ :=
    ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hunion)
  have hb : centeredSumProbability (k + 1) (Finset.Icc 1 (k + 1 - 1)) =
      (stdGaussian (EuclideanSpace ℝ (Fin (k + 1)))).real (strictMinSet 0) := by
    rw [strictMinSet_zero_eq]
    rfl
  rw [hb, Measure.real, hS, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

end B0114

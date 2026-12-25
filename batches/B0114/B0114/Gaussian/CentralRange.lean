module

public import B0114.Flag.MultinomialLimit
public import B0114.Gaussian.MaximalInequality

@[expose] public section

namespace B0114

open MeasureTheory ProbabilityTheory Finset Complex
open scoped RealInnerProductSpace

variable {n : ℕ}

theorem map_inner_stdGaussian (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x => ⟪u, x⟫) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply_real, integral_map (by fun_prop : Measurable fun x :
    EuclideanSpace ℝ (Fin n) => ⟪u, x⟫).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have hinner : ∀ x : EuclideanSpace ℝ (Fin n),
      exp ((t : ℂ) * ((⟪u, x⟫ : ℝ) : ℂ) * I) = exp (((⟪x, t • u⟫ : ℝ) : ℂ) * I) := by
    intro x
    rw [real_inner_smul_right, real_inner_comm, Complex.ofReal_mul]
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian, charFun_gaussianReal, norm_smul, hu, mul_one,
    Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
  congr 1
  push_cast
  ring

theorem map_weightedSum_stdGaussianPi (w : Fin n → ℝ) (hw : ∑ l, w l ^ 2 = 1) :
    (stdGaussianPi n).map (fun ω => ∑ l, w l * ω l) = gaussianReal 0 1 := by
  have hu : ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simpa only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using hw
  have hcomp : (fun ω : Fin n → ℝ => ∑ l, w l * ω l) =
      (fun x : EuclideanSpace ℝ (Fin n) => ⟪(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin n)), x⟫) ∘
        WithLp.toLp 2 := by
    funext ω
    simp only [Function.comp_apply, real_inner_eq_sum]
  rw [hcomp, ← Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _), stdGaussianPi,
    map_pi_eq_stdGaussian, map_inner_stdGaussian _ hu]

theorem measureReal_lowerSum_gt (A : ℕ) (hA : 0 < A) (hAn : A ≤ n) (c : ℝ) :
    (stdGaussianPi n).real
        {ω | c < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} =
      (gaussianReal 0 1).real (Set.Ioi (c / Real.sqrt A)) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by exact_mod_cast hA)
  let w : Fin n → ℝ := fun l => if l.val < A then (Real.sqrt A)⁻¹ else 0
  have hw : ∑ l, w l ^ 2 = 1 := by
    have h1 : ∀ l : Fin n, w l ^ 2 = if l.val < A then (A : ℝ)⁻¹ else 0 := by
      intro l
      simp only [w]
      split_ifs
      · rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg A)]
      · ring
    simp only [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      card_filter_val_lt hAn, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hA.ne')
  have hsum : ∀ ω : Fin n → ℝ, ∑ l, w l * ω l =
      (Real.sqrt A)⁻¹ * ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l := by
    intro ω
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w]
    split_ifs <;> ring
  have hset : {ω : Fin n → ℝ | c < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} =
      (fun ω => ∑ l, w l * ω l) ⁻¹' Set.Ioi (c / Real.sqrt A) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioi, hsum]
    rw [inv_mul_eq_div, div_lt_div_iff_of_pos_right hsA]
  rw [hset, ← map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    map_weightedSum_stdGaussianPi w hw]

theorem lowerSum_eq_blockSum (a : ℕ) (ω : Fin n → ℝ) :
    ∑ l ∈ univ.filter (fun l : Fin n => l.val < a), ω l = blockSum 0 a ω :=
  Finset.sum_congr (Finset.filter_congr fun _ _ => (and_iff_right (Nat.zero_le _)).symm)
    fun _ _ => rfl

theorem sum_eq_blockSum (ω : Fin n → ℝ) : ∑ i, ω i = blockSum 0 n ω := by
  rw [← lowerSum_eq_blockSum, Finset.filter_true_of_mem fun l _ => l.isLt]

theorem rpow_neg_three_halves {δ : ℝ} (hδ : 0 < δ) :
    δ ^ (-(3 : ℝ) / 2) = (δ * Real.sqrt δ)⁻¹ := by
  have h : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
  rw [neg_div, Real.rpow_neg hδ.le, h, Real.rpow_add hδ, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem centeredSumProbability_eq_measureReal (n : ℕ) (J : Finset ℕ) :
    centeredSumProbability n J = (stdGaussianPi n).real {ω : Fin n → ℝ | ∀ a ∈ J,
      0 < ∑ l ∈ univ.filter (fun l : Fin n => l.val < a), (ω l - (∑ i, ω i) / n)} := by
  have hmeas := (isOpen_chainSet n J fun a =>
    univ.filter fun l : Fin n => l.val < a).measurableSet
  have h : centeredSumProbability n J = (stdGaussian (EuclideanSpace ℝ (Fin n))).real
      (chainSet n J fun a => univ.filter fun l : Fin n => l.val < a) := rfl
  rw [h, ← map_pi_eq_stdGaussian, map_measureReal_apply (WithLp.measurable_toLp 2 _) hmeas,
    stdGaussianPi]
  exact congrArg (Measure.real _) (Set.ext fun ω => Iff.rfl)

theorem sum_sub_mean_pos_of_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (hn : 0 < n)
    (J : Finset ℕ) (hJ : ∀ a ∈ J, a ≤ n ∧ δ * n ≤ a ∧ (a : ℝ) ≤ (1 - δ) * n) {A : ℕ}
    (hAJ : ∀ a ∈ J, A ≤ a) (hAn : A ≤ n) (ω : Fin n → ℝ)
    (h1 : 4 / δ * Real.sqrt n < blockSum 0 A ω)
    (h2 : ∀ a ∈ Finset.Icc A n, |blockSum A a ω| ≤ 2 * Real.sqrt n) :
    ∀ a ∈ J, 0 < ∑ l ∈ univ.filter (fun l : Fin n => l.val < a), (ω l - (∑ i, ω i) / n) := by
  intro a ha
  obtain ⟨han, ha0, ha1⟩ := hJ a ha
  have hAa := hAJ a ha
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hval : ∑ l ∈ univ.filter (fun l : Fin n => l.val < a), (ω l - (∑ i, ω i) / n) =
      blockSum 0 a ω - a / n * blockSum 0 n ω := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_filter_val_lt han, nsmul_eq_mul,
      lowerSum_eq_blockSum, sum_eq_blockSum]
    ring
  rw [hval]
  have e1 := blockSum_add 0 A a (Nat.zero_le A) hAa ω
  have e2 := blockSum_add 0 A n (Nat.zero_le A) hAn ω
  refine sub_mul_pos_of_bounds hδ0 hδ hnpos ha0 ha1 h1 ?_ ?_
  · rw [e1, add_sub_cancel_left]
    exact h2 a (Finset.mem_Icc.mpr ⟨hAa, han⟩)
  · rw [e2, add_sub_cancel_left]
    exact h2 n (Finset.mem_Icc.mpr ⟨hAn, le_rfl⟩)

theorem measureReal_Ioi_le_lowerSum {δ : ℝ} (hδ0 : 0 < δ) {A : ℕ} (hApos : 0 < A)
    (hAn : A ≤ n) (hA : δ * n ≤ A) :
    (gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2))) ≤
      (stdGaussianPi n).real
        {ω | 4 / δ * Real.sqrt n < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} := by
  rw [measureReal_lowerSum_gt A hApos hAn]
  refine measureReal_mono (Set.Ioi_subset_Ioi ?_)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr (by exact_mod_cast hApos)
  have hsδ : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ0
  have key : Real.sqrt n * Real.sqrt δ ≤ Real.sqrt A := by
    rw [← Real.sqrt_mul hn0]
    exact Real.sqrt_le_sqrt (by rw [mul_comm]; exact hA)
  have h1 : Real.sqrt n ≤ Real.sqrt A / Real.sqrt δ := (le_div_iff₀ hsδ).mpr key
  rw [div_le_iff₀ hsA, rpow_neg_three_halves hδ0]
  calc 4 / δ * Real.sqrt n ≤ 4 / δ * (Real.sqrt A / Real.sqrt δ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4 * (δ * Real.sqrt δ)⁻¹ * Real.sqrt A := by
        rw [mul_inv]
        ring

theorem measureReal_inter_preimage_eq_mul (S T : Finset (Fin n)) (hST : Disjoint S T)
    {F₁ : Set (S → ℝ)} {F₂ : Set (T → ℝ)} (h₁ : MeasurableSet F₁) (h₂ : MeasurableSet F₂) :
    (stdGaussianPi n).real ((fun (ω : Fin n → ℝ) (i : S) => ω i) ⁻¹' F₁ ∩
        (fun (ω : Fin n → ℝ) (i : T) => ω i) ⁻¹' F₂) =
      (stdGaussianPi n).real ((fun (ω : Fin n → ℝ) (i : S) => ω i) ⁻¹' F₁) *
        (stdGaussianPi n).real ((fun (ω : Fin n → ℝ) (i : T) => ω i) ⁻¹' F₂) := by
  have hiI : iIndepFun (fun (l : Fin n) (ω : Fin n → ℝ) => ω l) (stdGaussianPi n) := by
    unfold stdGaussianPi
    exact iIndepFun_pi (X := fun _ => id) fun _ => measurable_id.aemeasurable
  have hind := hiI.indepFun_finset S T hST fun l => measurable_pi_apply l
  have h := hind.measure_inter_preimage_eq_mul F₁ F₂ h₁ h₂
  simp only [measureReal_def]
  rw [h, ENNReal.toReal_mul]

theorem sum_ite_eq_blockSum (A a : ℕ) (ω : Fin n → ℝ) :
    (∑ i : (univ.filter fun l : Fin n => A ≤ l.val), if (i : Fin n).val < a then ω i else 0) =
      blockSum A a ω := by
  rw [Finset.sum_coe_sort (univ.filter fun l : Fin n => A ≤ l.val)
    fun l => if l.val < a then ω l else 0, ← Finset.sum_filter, Finset.filter_filter]
  rfl

theorem measurableSet_sum_gt (S : Finset (Fin n)) (c : ℝ) :
    MeasurableSet {y : S → ℝ | c < ∑ i, y i} :=
  measurableSet_lt measurable_const (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

theorem measurableSet_compl_biUnion (T : Finset (Fin n)) (A : ℕ) (t : ℝ) :
    MeasurableSet (⋃ a ∈ Finset.Icc A n,
      {y : T → ℝ | t < |∑ i : T, if (i : Fin n).val < a then y i else 0|})ᶜ := by
  refine (Finset.measurableSet_biUnion _ fun a _ => ?_).compl
  have h : Measurable fun y : T → ℝ => ∑ i : T, if (i : Fin n).val < a then y i else 0 :=
    Finset.measurable_sum _ fun i _ =>
      (measurable_pi_apply i).ite (MeasurableSet.const _) measurable_const
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp h)

theorem preimage_sum_gt (S : Finset (Fin n)) (c : ℝ) :
    (fun (ω : Fin n → ℝ) (i : S) => ω i) ⁻¹' {y | c < ∑ i, y i} =
      {ω | c < ∑ l ∈ S, ω l} := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [Finset.sum_coe_sort S fun l => ω l]

theorem preimage_compl_biUnion (A : ℕ) (t : ℝ) :
    (fun (ω : Fin n → ℝ) (i : (univ.filter fun l : Fin n => A ≤ l.val)) => ω i) ⁻¹'
      (⋃ a ∈ Finset.Icc A n, {y : (univ.filter fun l : Fin n => A ≤ l.val) → ℝ |
        t < |∑ i : (univ.filter fun l : Fin n => A ≤ l.val),
          if (i : Fin n).val < a then y i else 0|})ᶜ =
      (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | t < |blockSum A a ω|})ᶜ := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
    sum_ite_eq_blockSum]

theorem measureReal_lowerSum_inter_eq_mul (A : ℕ) (c t : ℝ) :
    (stdGaussianPi n).real
        ({ω | c < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} ∩
          (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | t < |blockSum A a ω|})ᶜ) =
      (stdGaussianPi n).real {ω | c < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} *
        (stdGaussianPi n).real
          (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | t < |blockSum A a ω|})ᶜ := by
  have hST : Disjoint (univ.filter fun l : Fin n => l.val < A)
      (univ.filter fun l : Fin n => A ≤ l.val) := by
    rw [Finset.disjoint_filter]
    intro l _ h1 h2
    omega
  rw [← preimage_sum_gt _ c, ← preimage_compl_biUnion A t]
  exact measureReal_inter_preimage_eq_mul _ _ hST (measurableSet_sum_gt _ c)
    (measurableSet_compl_biUnion _ A t)

theorem three_quarters_le_measureReal_compl {A : ℕ} (hAn : A ≤ n) (hn : 0 < n) :
    3 / 4 ≤ (stdGaussianPi n).real
      (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | 2 * Real.sqrt n < |blockSum A a ω|})ᶜ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hK := sq_mul_measureReal_le A hAn (mul_pos two_pos hs)
  have hss : (2 * Real.sqrt n) ^ 2 = 4 * n := by
    rw [mul_pow, Real.sq_sqrt hnpos.le]
    ring
  rw [hss] at hK
  have hm : MeasurableSet
      (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | 2 * Real.sqrt n < |blockSum A a ω|}) :=
    Finset.measurableSet_biUnion _ fun a _ =>
      measurableSet_lt measurable_const (measurable_abs_blockSum A a)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hp : (stdGaussianPi n).real
      (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | 2 * Real.sqrt n < |blockSum A a ω|}) ≤ 1 / 4 := by
    nlinarith
  rw [probReal_compl_eq_one_sub₀ hm.nullMeasurableSet]
  linarith

theorem centralRangeProbability :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ n : ℕ, 2 ≤ n →
      3 / 4 * (gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2))) ≤
        centeredSumProbability n
          ((Finset.Icc 1 (n - 1)).filter fun a => δ * n ≤ a ∧ (a : ℝ) ≤ (1 - δ) * n) := by
  intro δ hδ0 hδ n hn
  have hΦ0 : 0 ≤ (gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2))) :=
    measureReal_nonneg
  have hΦ1 : (gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2))) ≤ 1 :=
    measureReal_le_one
  have hnpos : 0 < n := by omega
  rw [centeredSumProbability_eq_measureReal]
  generalize hJ : ((Finset.Icc 1 (n - 1)).filter
    fun a : ℕ => δ * n ≤ a ∧ (a : ℝ) ≤ (1 - δ) * n) = J
  have hmem : ∀ a ∈ J, 1 ≤ a ∧ a ≤ n ∧ δ * n ≤ a ∧ (a : ℝ) ≤ (1 - δ) * n := by
    intro a ha
    rw [← hJ, Finset.mem_filter, Finset.mem_Icc] at ha
    obtain ⟨⟨h1, h2⟩, h3⟩ := ha
    exact ⟨h1, by omega, h3⟩
  rcases J.eq_empty_or_nonempty with hJe | hne
  · subst hJe
    calc 3 / 4 * (gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2))) ≤ 1 := by linarith
      _ = (stdGaussianPi n).real Set.univ := probReal_univ.symm
      _ = _ := congrArg (Measure.real _) (Set.ext fun ω => by simp)
  obtain ⟨A, hAJ, hAle⟩ : ∃ A ∈ J, ∀ a ∈ J, A ≤ a :=
    ⟨J.min' hne, J.min'_mem hne, fun a ha => J.min'_le a ha⟩
  obtain ⟨hA1, hAn, hA0, -⟩ := hmem A hAJ
  have hsub : {ω : Fin n → ℝ |
        4 / δ * Real.sqrt n < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} ∩
      (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | 2 * Real.sqrt n < |blockSum A a ω|})ᶜ ⊆
      {ω : Fin n → ℝ | ∀ a ∈ J,
        0 < ∑ l ∈ univ.filter (fun l : Fin n => l.val < a), (ω l - (∑ i, ω i) / n)} := by
    rintro ω ⟨h1, h2⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at h2
    simp only [Set.mem_ofPred_eq, lowerSum_eq_blockSum] at h1
    exact sum_sub_mean_pos_of_bounds hδ0 hδ hnpos J (fun a ha => (hmem a ha).2) hAle hAn ω h1 h2
  have hE1 := measureReal_Ioi_le_lowerSum hδ0 (by omega) hAn hA0
  have hE2 := three_quarters_le_measureReal_compl hAn hnpos
  have hprod := measureReal_lowerSum_inter_eq_mul (n := n) A (4 / δ * Real.sqrt n)
    (2 * Real.sqrt n)
  calc 3 / 4 * (gaussianReal 0 1).real (Set.Ioi (4 * δ ^ (-(3 : ℝ) / 2))) ≤
        (stdGaussianPi n).real
            (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | 2 * Real.sqrt n < |blockSum A a ω|})ᶜ *
          (stdGaussianPi n).real {ω : Fin n → ℝ |
            4 / δ * Real.sqrt n < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} :=
        mul_le_mul hE2 hE1 hΦ0 measureReal_nonneg
    _ = (stdGaussianPi n).real ({ω : Fin n → ℝ |
            4 / δ * Real.sqrt n < ∑ l ∈ univ.filter (fun l : Fin n => l.val < A), ω l} ∩
          (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | 2 * Real.sqrt n < |blockSum A a ω|})ᶜ) := by
        rw [hprod]
        exact mul_comm _ _
    _ ≤ _ := measureReal_mono hsub

end B0114

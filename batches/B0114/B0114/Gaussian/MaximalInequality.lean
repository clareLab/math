module

public import B0114.Gaussian.PartialSumBound
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace B0114

open MeasureTheory ProbabilityTheory Finset

noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance (n : ℕ) : IsProbabilityMeasure (stdGaussianPi n) := by
  unfold stdGaussianPi
  infer_instance

def reflection {n : ℕ} (l : Fin n) (ω : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i = l then -ω i else ω i

variable {n : ℕ}

theorem reflection_apply_of_ne {l i : Fin n} (h : i ≠ l) (ω : Fin n → ℝ) :
    reflection l ω i = ω i := ite_eq_right h

theorem reflection_apply_self (l : Fin n) (ω : Fin n → ℝ) : reflection l ω l = -ω l :=
  ite_eq_left rfl

theorem measurable_reflection (l : Fin n) : Measurable (reflection l) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i = l
  · simp only [reflection, ite_eq_left h]
    exact (measurable_pi_apply i).neg
  · simp only [reflection, ite_eq_right h]
    exact measurable_pi_apply i

theorem map_reflection (l : Fin n) :
    (stdGaussianPi n).map (reflection l) = stdGaussianPi n := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_reflection l) (MeasurableSet.univ_pi hs)]
  have hpre : reflection l ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => (fun x : ℝ => if i = l then -x else x) ⁻¹' s i := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, reflection]
  rw [hpre, stdGaussianPi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i = l
  · simp only [ite_eq_left h]
    rw [← Measure.map_apply measurable_neg (hs i), gaussianReal_map_neg, neg_zero]
  · simp only [ite_eq_right h, Set.preimage_id']

theorem integral_comp_reflection (l : Fin n) (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (reflection l ω) ∂stdGaussianPi n = ∫ ω, F ω ∂stdGaussianPi n := by
  rw [← integral_map (measurable_reflection l).aemeasurable hF.aestronglyMeasurable,
    map_reflection]

theorem integral_mul_coord_eq_zero (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (l : Fin n)
    (hfl : ∀ ω, f (reflection l ω) = f ω) :
    ∫ ω, f ω * ω l ∂stdGaussianPi n = 0 := by
  have h := integral_comp_reflection l (fun ω => f ω * ω l)
    (hf.mul (measurable_pi_apply l))
  have hcomp : ∀ ω, f (reflection l ω) * reflection l ω l = -(f ω * ω l) := by
    intro ω
    rw [hfl, reflection_apply_self]
    ring
  simp only [hcomp, integral_neg] at h
  linarith

theorem map_eval_stdGaussianPi (l : Fin n) :
    (stdGaussianPi n).map (fun ω => ω l) = gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply l) hs]
  have hpre : (fun ω : Fin n → ℝ => ω l) ⁻¹' s =
      Set.univ.pi (fun i => if i = l then s else Set.univ) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i = l
      · subst hi
        simpa using h
      · simp [hi]
    · intro h
      simpa using h l
  rw [hpre, stdGaussianPi, Measure.pi_pi, Finset.prod_eq_single l
    (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ l) h)]
  simp

theorem integrable_sq_gaussianReal : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 2).integrable_sq

theorem integrable_coord_sq (l : Fin n) :
    Integrable (fun ω : Fin n → ℝ => ω l ^ 2) (stdGaussianPi n) := by
  have h := integrable_sq_gaussianReal
  rw [← map_eval_stdGaussianPi l] at h
  exact (integrable_map_measure (g := fun x : ℝ => x ^ 2)
    (continuous_pow 2).aestronglyMeasurable (measurable_pi_apply l).aemeasurable).mp h

theorem integrable_coord_mul (l l' : Fin n) :
    Integrable (fun ω : Fin n → ℝ => ω l * ω l') (stdGaussianPi n) := by
  refine Integrable.mono' (((integrable_coord_sq l).add (integrable_coord_sq l')).div_const 2)
    ((measurable_pi_apply l).mul (measurable_pi_apply l')).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  show |ω l * ω l'| ≤ (ω l ^ 2 + ω l' ^ 2) / 2
  rw [abs_mul]
  have := two_mul_le_add_sq |ω l| |ω l'|
  rw [sq_abs, sq_abs] at this
  linarith

theorem integral_coord_sq (l : Fin n) : ∫ ω, ω l ^ 2 ∂stdGaussianPi n = 1 := by
  have h := integral_map (μ := stdGaussianPi n) (measurable_pi_apply l).aemeasurable
    (f := fun x : ℝ => x ^ 2) (continuous_pow 2).aestronglyMeasurable
  rw [map_eval_stdGaussianPi] at h
  rw [← h]
  have hv := variance_of_integral_eq_zero (μ := gaussianReal 0 1) (X := id)
    measurable_id.aemeasurable (by simp)
  rw [variance_id_gaussianReal] at hv
  simpa using hv.symm

theorem integral_coord_mul_of_ne {l l' : Fin n} (h : l ≠ l') :
    ∫ ω, ω l' * ω l ∂stdGaussianPi n = 0 :=
  integral_mul_coord_eq_zero (fun ω => ω l') (measurable_pi_apply l') l
    fun ω => reflection_apply_of_ne (Ne.symm h) ω

theorem integrable_sum_mul_sum (s t : Finset (Fin n)) :
    Integrable (fun ω : Fin n → ℝ => (∑ l ∈ s, ω l) * ∑ l ∈ t, ω l) (stdGaussianPi n) := by
  simp_rw [Finset.sum_mul_sum]
  exact integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
    integrable_coord_mul l l'

theorem integral_sum_sq (s : Finset (Fin n)) :
    ∫ ω, (∑ l ∈ s, ω l) ^ 2 ∂stdGaussianPi n = s.card := by
  have hfun : (fun ω : Fin n → ℝ => (∑ l ∈ s, ω l) ^ 2) =
      fun ω => ∑ l ∈ s, ∑ l' ∈ s, ω l' * ω l := by
    funext ω
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
  rw [hfun, integral_finsetSum _ fun l _ => integrable_finsetSum _ fun l' _ =>
    integrable_coord_mul l' l]
  have hrow : ∀ l ∈ s, ∫ ω, ∑ l' ∈ s, ω l' * ω l ∂stdGaussianPi n = 1 := by
    intro l hl
    rw [integral_finsetSum _ fun l' _ => integrable_coord_mul l' l,
      Finset.sum_eq_single l (fun l' _ hl' => integral_coord_mul_of_ne (Ne.symm hl'))
        (fun h' => absurd hl h')]
    simp_rw [← sq]
    exact integral_coord_sq l
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_one]

def blockSum (A a : ℕ) (ω : Fin n → ℝ) : ℝ :=
  ∑ l ∈ univ.filter (fun l : Fin n => A ≤ l.val ∧ l.val < a), ω l

theorem measurable_blockSum (A a : ℕ) : Measurable (blockSum (n := n) A a) :=
  Finset.measurable_sum _ fun l _ => measurable_pi_apply l

theorem measurable_abs_blockSum (A a : ℕ) :
    Measurable fun ω : Fin n → ℝ => |blockSum A a ω| :=
  continuous_abs.measurable.comp (measurable_blockSum A a)

theorem blockSum_reflection (A a : ℕ) {l : Fin n} (hl : a ≤ l.val) (ω : Fin n → ℝ) :
    blockSum A a (reflection l ω) = blockSum A a ω := by
  refine Finset.sum_congr rfl fun l' hl' => reflection_apply_of_ne ?_ ω
  intro e
  have := (Finset.mem_filter.mp hl').2.2
  rw [e] at this
  omega

theorem blockSum_add (A a c : ℕ) (hA : A ≤ a) (hc : a ≤ c) (ω : Fin n → ℝ) :
    blockSum A c ω = blockSum A a ω + blockSum a c ω := by
  unfold blockSum
  rw [← Finset.sum_filter_add_sum_filter_not
    (univ.filter fun l : Fin n => A ≤ l.val ∧ l.val < c) (fun l : Fin n => l.val < a),
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · refine Finset.sum_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  · refine Finset.sum_congr (Finset.filter_congr fun l _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by omega, h2⟩, by omega⟩

theorem card_filter_le_lt (A : ℕ) (_hA : A ≤ n) :
    (univ.filter fun l : Fin n => A ≤ l.val ∧ l.val < n).card = n - A := by
  have h : (univ.filter fun l : Fin n => A ≤ l.val ∧ l.val < n).map Fin.valEmbedding =
      Finset.Ico A n := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact hk
    · intro hm
      exact ⟨⟨m, hm.2⟩, hm, rfl⟩
  rw [← Finset.card_map, h, Nat.card_Ico]

theorem integral_blockSum_sq (A : ℕ) (hA : A ≤ n) :
    ∫ ω, blockSum A n ω ^ 2 ∂stdGaussianPi n = n - A := by
  unfold blockSum
  rw [integral_sum_sq, card_filter_le_lt A hA, Nat.cast_sub hA]

theorem integrable_blockSum_mul (A a B b : ℕ) :
    Integrable (fun ω => blockSum A a ω * blockSum B b ω) (stdGaussianPi n) :=
  integrable_sum_mul_sum _ _

theorem integral_indicator_blockSum_sq_le (A a : ℕ) (hA : A ≤ a) (hn : a ≤ n)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B)
    (hBl : ∀ l : Fin n, a ≤ l.val → ∀ ω, reflection l ω ∈ B ↔ ω ∈ B) :
    ∫ ω, B.indicator (fun ω => blockSum A a ω ^ 2) ω ∂stdGaussianPi n ≤
      ∫ ω, B.indicator (fun ω => blockSum A n ω ^ 2) ω ∂stdGaussianPi n := by
  have hcross : ∫ ω, B.indicator (fun ω => blockSum A a ω * blockSum a n ω) ω
      ∂stdGaussianPi n = 0 := by
    have hfun : (fun ω => B.indicator (fun ω => blockSum A a ω * blockSum a n ω) ω) =
        fun ω => ∑ l ∈ univ.filter (fun l : Fin n => a ≤ l.val ∧ l.val < n),
          B.indicator (fun ω => blockSum A a ω) ω * ω l := by
      funext ω
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω, blockSum, Finset.mul_sum]
      · simp only [Set.indicator_of_notMem hω, zero_mul, Finset.sum_const_zero]
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_eq_zero fun l hl => ?_
      have hal : a ≤ l.val := (Finset.mem_filter.mp hl).2.1
      refine integral_mul_coord_eq_zero _ ((measurable_blockSum A a).indicator hB) l
        fun ω => ?_
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω, Set.indicator_of_mem ((hBl l hal ω).mpr hω),
          blockSum_reflection A a hal]
      · simp only [Set.indicator_of_notMem hω,
          Set.indicator_of_notMem fun h' => hω ((hBl l hal ω).mp h')]
    · intro l _
      have hint : Integrable (fun ω => blockSum A a ω * ω l) (stdGaussianPi n) := by
        have := integrable_sum_mul_sum (n := n)
          (univ.filter fun l : Fin n => A ≤ l.val ∧ l.val < a) {l}
        simpa only [Finset.sum_singleton, blockSum] using this
      have := hint.indicator hB
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]
      · simp only [Set.indicator_of_notMem hω, zero_mul]
  have hpt : ∀ ω, B.indicator (fun ω => blockSum A a ω ^ 2) ω +
      2 * B.indicator (fun ω => blockSum A a ω * blockSum a n ω) ω ≤
        B.indicator (fun ω => blockSum A n ω ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ B
    · simp only [Set.indicator_of_mem hω]
      rw [blockSum_add A a n hA hn ω]
      nlinarith [sq_nonneg (blockSum a n ω)]
    · simp only [Set.indicator_of_notMem hω]
      norm_num
  have hi1 : Integrable (fun ω => B.indicator (fun ω => blockSum A a ω ^ 2) ω)
      (stdGaussianPi n) := by
    have := (integrable_blockSum_mul (n := n) A a A a).indicator hB
    simpa only [← sq] using this
  have hi2 : Integrable (fun ω => B.indicator
      (fun ω => blockSum A a ω * blockSum a n ω) ω) (stdGaussianPi n) :=
    (integrable_blockSum_mul A a a n).indicator hB
  have hi3 : Integrable (fun ω => B.indicator (fun ω => blockSum A n ω ^ 2) ω)
      (stdGaussianPi n) := by
    have := (integrable_blockSum_mul (n := n) A n A n).indicator hB
    simpa only [← sq] using this
  have hmono : ∫ ω, (B.indicator (fun ω => blockSum A a ω ^ 2) ω +
      2 * B.indicator (fun ω => blockSum A a ω * blockSum a n ω) ω) ∂stdGaussianPi n ≤
      ∫ ω, B.indicator (fun ω => blockSum A n ω ^ 2) ω ∂stdGaussianPi n :=
    integral_mono (hi1.add (hi2.const_mul 2)) hi3 hpt
  rw [integral_add hi1 (hi2.const_mul 2), integral_const_mul, hcross, mul_zero,
    add_zero] at hmono
  exact hmono

theorem sq_mul_measureReal_le (A : ℕ) (hA : A ≤ n) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (stdGaussianPi n).real
      (⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | t < |blockSum A a ω|}) ≤ n - A := by
  set Ev := ⋃ a ∈ Finset.Icc A n, {ω : Fin n → ℝ | t < |blockSum A a ω|} with hEv
  let B : ℕ → Set (Fin n → ℝ) := fun a => {ω | t < |blockSum A a ω|} ∩
    ⋂ a' ∈ Finset.Ico A a, {ω | |blockSum A a' ω| ≤ t}
  have hmeasB : ∀ a, MeasurableSet (B a) := fun a =>
    (measurableSet_lt measurable_const (measurable_abs_blockSum A a)).inter
      (Finset.measurableSet_biInter _ fun a' _ =>
        measurableSet_le (measurable_abs_blockSum A a') measurable_const)
  have hmeasEv : MeasurableSet Ev := Finset.measurableSet_biUnion _ fun a _ =>
    measurableSet_lt measurable_const (measurable_abs_blockSum A a)
  have hmemB : ∀ a ω, ω ∈ B a ↔
      t < |blockSum A a ω| ∧ ∀ a' ∈ Finset.Ico A a, |blockSum A a' ω| ≤ t := by
    intro a ω
    simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
  have hBl : ∀ a, ∀ l : Fin n, a ≤ l.val → ∀ ω, reflection l ω ∈ B a ↔ ω ∈ B a := by
    intro a l hl ω
    rw [hmemB, hmemB, blockSum_reflection A a hl]
    refine and_congr Iff.rfl (forall₂_congr fun a' ha' => ?_)
    have := (Finset.mem_Ico.mp ha').2
    rw [blockSum_reflection A a' (by omega)]
  have hdisj : ∀ a ∈ Finset.Icc A n, ∀ b ∈ Finset.Icc A n, a ≠ b → ∀ ω,
      ω ∈ B a → ω ∉ B b := by
    intro a ha b hb hab ω hωa hωb
    rw [hmemB] at hωa hωb
    rcases lt_or_gt_of_ne hab with h | h
    · exact absurd (hωb.2 a (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ha).1, h⟩))
        (not_le.mpr hωa.1)
    · exact absurd (hωa.2 b (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hb).1, h⟩))
        (not_le.mpr hωb.1)
  have hnn : ∀ (a k : ℕ) ω, 0 ≤ (B a).indicator (fun ω => blockSum A k ω ^ 2) ω :=
    fun a k ω => Set.indicator_nonneg (fun ω _ => sq_nonneg _) ω
  have hpt1 : ∀ ω, t ^ 2 * Ev.indicator 1 ω ≤
      ∑ a ∈ Finset.Icc A n, (B a).indicator (fun ω => blockSum A a ω ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ Ev
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have hne : ((Finset.Icc A n).filter fun a => t < |blockSum A a ω|).Nonempty := by
        simp only [hEv, Set.mem_iUnion, Set.mem_ofPred_eq] at hω
        obtain ⟨a, ha, hta⟩ := hω
        exact ⟨a, Finset.mem_filter.mpr ⟨ha, hta⟩⟩
      have ha₀ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      set a₀ := ((Finset.Icc A n).filter fun a => t < |blockSum A a ω|).min' hne
      have hωB : ω ∈ B a₀ := by
        rw [hmemB]
        refine ⟨ha₀.2, fun a' ha' => ?_⟩
        by_contra hlt
        push Not at hlt
        have h1 := (Finset.mem_Ico.mp ha').1
        have h2 := (Finset.mem_Ico.mp ha').2
        have h3 := (Finset.mem_Icc.mp ha₀.1).2
        have hmem : a' ∈ (Finset.Icc A n).filter fun a => t < |blockSum A a ω| :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, hlt⟩
        have hle : a₀ ≤ a' := Finset.min'_le _ _ hmem
        omega
      have hsq : t ^ 2 < blockSum A a₀ ω ^ 2 := by
        rw [← sq_abs (blockSum A a₀ ω)]
        exact pow_lt_pow_left₀ ha₀.2 ht.le two_ne_zero
      calc t ^ 2 ≤ (B a₀).indicator (fun ω => blockSum A a₀ ω ^ 2) ω := by
            rw [Set.indicator_of_mem hωB]
            exact hsq.le
        _ ≤ _ := Finset.single_le_sum
            (f := fun a => (B a).indicator (fun ω => blockSum A a ω ^ 2) ω)
            (fun a _ => hnn a a ω) ha₀.1
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact Finset.sum_nonneg fun a _ => hnn a a ω
  have hpt2 : ∀ ω, ∑ a ∈ Finset.Icc A n, (B a).indicator (fun ω => blockSum A n ω ^ 2) ω ≤
      blockSum A n ω ^ 2 := by
    intro ω
    by_cases hex : ∃ a ∈ Finset.Icc A n, ω ∈ B a
    · obtain ⟨a, ha, hωa⟩ := hex
      rw [Finset.sum_eq_single a (fun b hb hba => Set.indicator_of_notMem
          (hdisj a ha b hb (Ne.symm hba) ω hωa) _) (fun h' => absurd ha h')]
      simp only [Set.indicator_of_mem hωa, le_refl]
    · push Not at hex
      rw [Finset.sum_eq_zero fun a ha => Set.indicator_of_notMem (hex a ha) _]
      exact sq_nonneg _
  have hsqi : ∀ k, Integrable (fun ω => blockSum A k ω ^ 2) (stdGaussianPi n) := fun k => by
    simpa only [← sq] using integrable_blockSum_mul (n := n) A k A k
  have hiB : ∀ a k, Integrable (fun ω => (B a).indicator (fun ω => blockSum A k ω ^ 2) ω)
      (stdGaussianPi n) := fun a k => (hsqi k).indicator (hmeasB a)
  have hiEv : Integrable (fun ω => t ^ 2 * Ev.indicator 1 ω) (stdGaussianPi n) :=
    ((integrable_const (1 : ℝ)).indicator hmeasEv).const_mul _
  calc t ^ 2 * (stdGaussianPi n).real Ev = ∫ ω, t ^ 2 * Ev.indicator 1 ω ∂stdGaussianPi n := by
        rw [integral_const_mul, integral_indicator_one hmeasEv]
    _ ≤ ∫ ω, ∑ a ∈ Finset.Icc A n, (B a).indicator (fun ω => blockSum A a ω ^ 2) ω
          ∂stdGaussianPi n :=
        integral_mono hiEv (integrable_finsetSum _ fun a _ => hiB a a) hpt1
    _ = ∑ a ∈ Finset.Icc A n, ∫ ω, (B a).indicator (fun ω => blockSum A a ω ^ 2) ω
          ∂stdGaussianPi n := integral_finsetSum _ fun a _ => hiB a a
    _ ≤ ∑ a ∈ Finset.Icc A n, ∫ ω, (B a).indicator (fun ω => blockSum A n ω ^ 2) ω
          ∂stdGaussianPi n := Finset.sum_le_sum fun a ha =>
        integral_indicator_blockSum_sq_le A a (Finset.mem_Icc.mp ha).1
          (Finset.mem_Icc.mp ha).2 (B a) (hmeasB a) (hBl a)
    _ = ∫ ω, ∑ a ∈ Finset.Icc A n, (B a).indicator (fun ω => blockSum A n ω ^ 2) ω
          ∂stdGaussianPi n := (integral_finsetSum _ fun a _ => hiB a n).symm
    _ ≤ ∫ ω, blockSum A n ω ^ 2 ∂stdGaussianPi n :=
        integral_mono (integrable_finsetSum _ fun a _ => hiB a n) (hsqi n) hpt2
    _ = n - A := integral_blockSum_sq A hA

end B0114

module

public import B0182.Range.DegreeOne
public import B0182.ShiftSystem.Abramov
public import B0182.Correspondence.InverseAbramov
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology
open scoped BigOperators ComplexConjugate ENNReal

section Polynomial

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X] {μ : Measure X}

theorem isPolynomial_zero (k : ℕ) : Statements.IsPolynomial Γ μ k fun _ => 0 :=
  ⟨measurable_const, fun γ => ae_of_all _ fun x => by simp⟩

theorem isPolynomial_add {k : ℕ} {P Q : X → UnitAddCircle}
    (hP : Statements.IsPolynomial Γ μ k P) (hQ : Statements.IsPolynomial Γ μ k Q) :
    Statements.IsPolynomial Γ μ k fun x => P x + Q x := by
  refine ⟨hP.1.add hQ.1, fun γ => ?_⟩
  filter_upwards [hP.2 γ, hQ.2 γ] with x h1 h2
  simp only [smul_add, Finset.sum_add_distrib, h1, h2, add_zero]

end Polynomial

section Model

variable {X Y : Type*} [mX : MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  [IsFiniteMeasure μ]

theorem integral_ofReal_mul_conj_eq_zero {a : X → ℝ} {v : X → ℂ} (ha : Measurable a)
    (hv : Measurable v) {C : ℝ} (haC : ∀ x, |a x| ≤ C) (hv1 : ∀ x, ‖v x‖ ≤ 1)
    (hre : ∫ x, a x * (v x).re ∂μ = 0) (him : ∫ x, a x * (v x).im ∂μ = 0) :
    ∫ x, (a x : ℂ) * conj (v x) ∂μ = 0 := by
  have e : ∀ x, (a x : ℂ) * conj (v x) =
      ((a x * (v x).re : ℝ) : ℂ) - ((a x * (v x).im : ℝ) : ℂ) * Complex.I := by
    intro x
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hb : ∀ (w : ℂ → ℝ), Measurable w → (∀ z, |w z| ≤ ‖z‖) →
      Integrable (fun x => ((a x * w (v x) : ℝ) : ℂ)) μ := by
    intro w hw hwz
    refine integrable_of_bound (Complex.measurable_ofReal.comp (ha.mul (hw.comp hv)))
      (C := C) fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc |a x| * |w (v x)| ≤ C * 1 :=
          mul_le_mul (haC x) ((hwz _).trans (hv1 x)) (abs_nonneg _)
            ((abs_nonneg _).trans (haC x))
      _ = C := mul_one C
  have i1 := hb Complex.re Complex.measurable_re Complex.abs_re_le_norm
  have i2 := (hb Complex.im Complex.measurable_im Complex.abs_im_le_norm).mul_const Complex.I
  simp_rw [e]
  rw [integral_sub i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    hre, him]
  simp

theorem integral_condExp_mul_eq {m : MeasurableSpace X} (hm : m ≤ mX) {h G : X → ℝ}
    (hh : Integrable h μ) (hG : StronglyMeasurable[m] G) {c : ℝ} (hGc : ∀ x, ‖G x‖ ≤ c) :
    ∫ x, condExp m μ h x * G x ∂μ = ∫ x, h x * G x ∂μ := by
  have e := condExp_stronglyMeasurable_mul_of_bound hm hG hh c (ae_of_all _ hGc)
  calc ∫ x, condExp m μ h x * G x ∂μ = ∫ x, (G * condExp m μ h) x ∂μ := by
        congr 1
        funext x
        exact mul_comm _ _
    _ = ∫ x, condExp m μ (G * h) x ∂μ := integral_congr_ae e.symm
    _ = ∫ x, (G * h) x ∂μ := integral_condExp hm
    _ = ∫ x, h x * G x ∂μ := by
        congr 1
        funext x
        exact mul_comm _ _

end Model

section Factor

variable {X Y : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem exists_measurable_comp_ae_eq_real {π : X → Y} (hπ : Measurable π) (hm : m ≤ mX)
    (hπm : Measurable[m] π) (hmπ : m ≤ MeasurableSpace.comap π ‹MeasurableSpace Y›)
    (w : ℕ → Y → ℂ) (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n y, ‖w n y‖ ≤ 1)
    (hH : ∀ u : X → ℂ, Measurable u → (∃ C, ∀ x, ‖u x‖ ≤ C) →
      (∀ n, ∫ x, u x * conj (w n (π x)) ∂μ = 0) → u =ᵐ[μ] 0)
    {h : X → ℝ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    ∃ g : Y → ℝ, Measurable g ∧ h =ᵐ[μ] g ∘ π := by
  have hhi : Integrable h μ := integrable_of_bound hh (C := C) fun x => by
    rw [Real.norm_eq_abs]
    exact hC x
  set k : X → ℝ := condExp m μ h with hkdef
  have hks : StronglyMeasurable[m] k := stronglyMeasurable_condExp
  have hkb : ∀ᵐ x ∂μ, |k x| ≤ C := ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hC)
  set C' : ℝ := max C 0 with hC'
  set k' : X → ℝ := fun x => if |k x| ≤ C then k x else 0 with hk'def
  have hk'm : Measurable[m] k' :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hks.measurable)
      measurable_const) hks.measurable
      measurable_const
  have hk'mX : Measurable k' := hk'm.mono hm le_rfl
  have hkk' : k =ᵐ[μ] k' := hkb.mono fun x hx => by simp only [hk'def, hx, ↓reduceIte]
  have hk'b : ∀ x, |k' x| ≤ C' := by
    intro x
    simp only [hk'def]
    split_ifs with hx
    · exact hx.trans (le_max_left _ _)
    · simp [hC']
  have horth : ∀ G : X → ℝ, StronglyMeasurable[m] G → (∀ x, ‖G x‖ ≤ 1) →
      ∫ x, (h x - k' x) * G x ∂μ = 0 := by
    intro G hG hG1
    have hGm : Measurable G := hG.measurable.mono hm le_rfl
    have i1 : Integrable (fun x => h x * G x) μ := integrable_of_bound (hh.mul hGm)
      (C := C * 1) fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hC x) (hG1 x) (norm_nonneg _) ((abs_nonneg _).trans (hC x))
    have i2 : Integrable (fun x => k' x * G x) μ := integrable_of_bound (hk'mX.mul hGm)
      (C := C' * 1) fun x => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul (hk'b x) (hG1 x) (norm_nonneg _) ((abs_nonneg _).trans (hk'b x))
    have e1 : ∫ x, k' x * G x ∂μ = ∫ x, k x * G x ∂μ :=
      integral_congr_ae (hkk'.mono fun x hx => by simp only [hx])
    simp_rw [sub_mul]
    rw [integral_sub i1 i2, e1, hkdef, integral_condExp_mul_eq hm hhi hG hG1, sub_self]
  have hu := hH (fun x => ((h x - k' x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (hh.sub hk'mX)) ⟨C + C', fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_sub _ _).trans (add_le_add (hC x) (hk'b x))⟩ fun n => by
    have hwm : Measurable[m] fun x => w n (π x) := (hw n).comp hπm
    refine integral_ofReal_mul_conj_eq_zero (hh.sub hk'mX) ((hw n).comp hπ)
      (C := C + C') (fun x => (abs_sub _ _).trans (add_le_add (hC x) (hk'b x)))
      (fun x => hw1 n (π x)) ?_ ?_
    · exact horth _ (Complex.measurable_re.comp hwm).stronglyMeasurable fun x =>
        (Complex.abs_re_le_norm _).trans (hw1 n (π x))
    · exact horth _ (Complex.measurable_im.comp hwm).stronglyMeasurable fun x =>
        (Complex.abs_im_le_norm _).trans (hw1 n (π x))
  obtain ⟨g, hg, hgk⟩ := (hk'm.mono hmπ le_rfl).exists_eq_measurable_comp
  refine ⟨g, hg, ?_⟩
  filter_upwards [hu] with x hx
  have hx' : h x - k' x = 0 := Complex.ofReal_eq_zero.1 hx
  rw [← hgk]
  linarith

theorem exists_measurable_comp_ae_eq {π : X → Y} (hπ : Measurable π) (hm : m ≤ mX)
    (hπm : Measurable[m] π) (hmπ : m ≤ MeasurableSpace.comap π ‹MeasurableSpace Y›)
    (w : ℕ → Y → ℂ)
    (hw : ∀ n, Measurable (w n)) (hw1 : ∀ n y, ‖w n y‖ ≤ 1)
    (hH : ∀ u : X → ℂ, Measurable u → (∃ C, ∀ x, ‖u x‖ ≤ C) →
      (∀ n, ∫ x, u x * conj (w n (π x)) ∂μ = 0) → u =ᵐ[μ] 0)
    {h : X → ℂ} (hh : Measurable h) {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) :
    ∃ g : Y → ℂ, Measurable g ∧ h =ᵐ[μ] g ∘ π := by
  obtain ⟨g1, hg1, h1⟩ := exists_measurable_comp_ae_eq_real hπ hm hπm hmπ w hw hw1 hH
    (Complex.measurable_re.comp hh) fun x => (Complex.abs_re_le_norm _).trans (hC x)
  obtain ⟨g2, hg2, h2⟩ := exists_measurable_comp_ae_eq_real hπ hm hπm hmπ w hw hw1 hH
    (Complex.measurable_im.comp hh) fun x => (Complex.abs_im_le_norm _).trans (hC x)
  refine ⟨fun y => (g1 y : ℂ) + (g2 y : ℂ) * Complex.I,
    (Complex.measurable_ofReal.comp hg1).add ((Complex.measurable_ofReal.comp hg2).mul_const _),
    ?_⟩
  filter_upwards [h1, h2] with x hx1 hx2
  simp only [Function.comp_apply] at hx1 hx2 ⊢
  rw [← hx1, ← hx2, Complex.re_add_im]

end Factor

section Abramov

variable {Γ X : Type*} [AddCommGroup Γ] [MeasurableSpace X] [AddAction Γ X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [VAddInvariantMeasure Γ X μ]
  [IsProbabilityMeasure μ]

theorem ae_eq_zero_of_forall_integral_mul_conj_eq_zero (herg : Statements.IsErgodicAction Γ μ)
    (hord : Statements.IsOfOrderAtMost Γ μ 1) (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)]
    (hE : Monotone E) (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) {u : X → ℂ} (hu : Measurable u)
    {C : ℝ} (hC : ∀ x, ‖u x‖ ≤ C)
    (horth : ∀ P, Statements.IsPolynomial Γ μ 1 P →
      ∫ x, u x * conj (AddCircle.toCircle (P x) : ℂ) ∂μ = 0) :
    u =ᵐ[μ] 0 := by
  refine hord u (memLp_top_of_bound hu.aestronglyMeasurable C (ae_of_all _ hC)) ?_
  by_contra hne
  have hpos : 0 < Statements.ghkPow (Γ := Γ) μ (1 + 1) u :=
    lt_of_le_of_ne (ghkPow_nonneg (Γ := Γ) (μ := μ) 1 hu hC) (Ne.symm hne)
  obtain ⟨P, hP, hcorr⟩ := exists_isPolynomial_one_of_ghkPow_pos herg E hE hcover hu hC hpos
  exact hcorr (horth P hP)

omit [MeasurableConstVAdd Γ X] [VAddInvariantMeasure Γ X μ] [IsProbabilityMeasure μ] in
theorem isPolynomial_comp_of_mem_closure {π : X → ℕ → UnitAddCircle}
    (hπ : ∀ n, Statements.IsPolynomial Γ μ 1 fun x => π x n)
    {Q : C(ℕ → UnitAddCircle, UnitAddCircle)}
    (hQ : Q ∈ AddSubgroup.closure (Set.range fun n : ℕ =>
      (⟨fun y => y n, continuous_apply n⟩ : C(ℕ → UnitAddCircle, UnitAddCircle)))) :
    Statements.IsPolynomial Γ μ 1 fun x => Q (π x) := by
  induction hQ using AddSubgroup.closure_induction with
  | mem Q hQ =>
    obtain ⟨n, rfl⟩ := hQ
    exact hπ n
  | zero => exact isPolynomial_zero 1
  | add Q R _ _ hQ hR => exact isPolynomial_add hQ hR
  | neg Q _ hQ => exact isPolynomial_neg hQ

theorem isAbramov_one [MeasurableSpace.CountablyGenerated X]
    (herg : Statements.IsErgodicAction Γ μ) (hord : Statements.IsOfOrderAtMost Γ μ 1)
    (E : ℕ → AddSubgroup Γ) [∀ n, Fintype (E n)] (hE : Monotone E)
    (hcover : ∀ γ : Γ, ∃ n, γ ∈ E n) : Statements.IsAbramov Γ μ 1 := by
  classical
  let Phase := {P : X → UnitAddCircle // Statements.IsPolynomial Γ μ 1 P}
  have hmem : ∀ P : Phase, MemLp (fun x => (AddCircle.toCircle (P.1 x) : ℂ)) 2 μ := fun P =>
    memLp_two_of_bound (measurable_toCircle_comp P.2.1) (C := 1) fun x => by simp
  let T : Phase → Lp ℂ 2 μ := fun P => (hmem P).toLp _
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 μ) := Lp.SecondCountableTopology
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Set.range T)
  have : Nonempty (Set.range T) := ⟨⟨T ⟨_, isPolynomial_zero 1⟩, ⟨_, rfl⟩⟩⟩
  obtain ⟨s, hs⟩ := hDc.exists_eq_range hDd.nonempty
  choose Pseq hPseq using fun n => (s n).2
  have hdense : ∀ P : Phase, T P ∈ closure (Set.range fun n => T (Pseq n)) := by
    intro P
    have h1 : (⟨T P, ⟨P, rfl⟩⟩ : Set.range T) ∈ closure D := by
      rw [hDd.closure_eq]
      exact Set.mem_univ _
    have h2 := mem_closure_image continuous_subtype_val.continuousAt h1
    refine closure_mono ?_ h2
    rintro _ ⟨v, hv, rfl⟩
    rw [hs] at hv
    obtain ⟨n, rfl⟩ := hv
    exact ⟨n, hPseq n⟩
  let π : X → ℕ → UnitAddCircle := fun x n => (Pseq n).1 x
  have hπm : Measurable π := measurable_pi_iff.2 fun n => (Pseq n).2.1
  let w : ℕ → (ℕ → UnitAddCircle) → ℂ := fun n y => (AddCircle.toCircle (y n) : ℂ)
  have hw : ∀ n, Measurable (w n) := fun n => measurable_toCircle_comp (measurable_pi_apply n)
  have hw1 : ∀ n y, ‖w n y‖ ≤ 1 := fun n y => by simp [w]
  have hH : ∀ u : X → ℂ, Measurable u → (∃ C, ∀ x, ‖u x‖ ≤ C) →
      (∀ n, ∫ x, u x * conj (w n (π x)) ∂μ = 0) → u =ᵐ[μ] 0 := by
    rintro u hu ⟨C, hC⟩ horth
    refine ae_eq_zero_of_forall_integral_mul_conj_eq_zero herg hord E hE hcover hu hC
      fun P hP => ?_
    have hU := memLp_two_of_bound (μ := μ) hu hC
    have hcl : IsClosed {v : Lp ℂ 2 μ | inner ℂ v (hU.toLp u) = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have hsub : Set.range (fun n => T (Pseq n)) ⊆ {v : Lp ℂ 2 μ | inner ℂ v (hU.toLp u) = 0} := by
      rintro _ ⟨n, rfl⟩
      show inner ℂ (T (Pseq n)) (hU.toLp u) = 0
      rw [inner_toLp_toLp]
      exact horth n
    have h3 := closure_minimal hsub hcl (hdense ⟨P, hP⟩)
    rw [Set.mem_ofPred_eq, inner_toLp_toLp] at h3
    exact h3
  let L : AddSubgroup C(ℕ → UnitAddCircle, UnitAddCircle) := AddSubgroup.closure
    (Set.range fun n : ℕ => (⟨fun y => y n, continuous_apply n⟩ : C(ℕ → UnitAddCircle,
      UnitAddCircle)))
  have hsep : ∀ x y : ℕ → UnitAddCircle, x ≠ y → ∃ P ∈ L, P x ≠ P y := by
    intro x y hxy
    obtain ⟨n, hn⟩ := Function.ne_iff.1 hxy
    exact ⟨⟨fun y => y n, continuous_apply n⟩, AddSubgroup.subset_closure ⟨n, rfl⟩, hn⟩
  have : IsProbabilityMeasure (Measure.map π μ) :=
    (Measure.isProbabilityMeasure_map_iff hπm.aemeasurable).2 inferInstance
  intro f hf ε hε
  obtain ⟨g0, hg0, -⟩ := hf.exists_simpleFunc_eLpNorm_sub_lt (by norm_num)
    (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  obtain ⟨C, hC⟩ := g0.exists_forall_norm_le
  obtain ⟨g, hg, hgg⟩ := exists_measurable_comp_ae_eq (m := MeasurableSpace.comap π inferInstance)
    hπm hπm.comap_le (comap_measurable π) le_rfl w hw hw1 hH g0.measurable hC
  have hgL : MemLp g 2 (Measure.map π μ) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable hπm.aemeasurable).2
      ((memLp_two_of_bound g0.measurable hC).ae_eq hgg)
  obtain ⟨n, c, Q, hQ, hlt⟩ := exists_eLpNorm_sub_sum_lt L (Measure.map π μ) hsep hgL
    (half_pos hε)
  refine ⟨n, c, fun i x => Q i (π x), fun i =>
    isPolynomial_comp_of_mem_closure (fun n => (Pseq n).2) (hQ i), ?_⟩
  have hsum : Measurable fun y : ℕ → UnitAddCircle =>
      g y - ∑ i, c i * (AddCircle.toCircle (Q i y) : ℂ) :=
    hg.sub (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_toCircle_comp (Q i).continuous.measurable))
  have e2 : eLpNorm (fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) 2 μ =
      eLpNorm (fun y => g y - ∑ i, c i * (AddCircle.toCircle (Q i y) : ℂ)) 2
        (Measure.map π μ) := by
    rw [eLpNorm_map_measure hsum.aestronglyMeasurable hπm.aemeasurable]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hgg] with x hx
    simp only [Function.comp_apply, hx]
  have hsplit : (fun x => f x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) =
      (f - ⇑g0) + fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit]
  calc eLpNorm ((f - ⇑g0) + fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) 2 μ
      ≤ eLpNorm (f - ⇑g0) 2 μ +
        eLpNorm (fun x => g0 x - ∑ i, c i * (AddCircle.toCircle (Q i (π x)) : ℂ)) 2 μ :=
        eLpNorm_add_le (by norm_num)
    _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
        rw [e2]
        exact ENNReal.add_lt_add hg0 hlt
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Abramov

end B0182

module

public import B0182.HostKra.DualLimit
public import B0182.Correspondence.Lipschitz
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

namespace B0182

open Finset MeasureTheory Filter Topology Metric
open scoped BigOperators ComplexConjugate ENNReal

section Hilbert

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem memLp_of_mem_unitBallFunctions {a : X → ℂ} (ha : a ∈ unitBallFunctions X) :
    MemLp a 2 μ :=
  MemLp.of_bound ha.1.aestronglyMeasurable 1 (ae_of_all _ ha.2)

theorem conj_mem_unitBallFunctions {a : X → ℂ} (ha : a ∈ unitBallFunctions X) :
    (fun x => conj (a x)) ∈ unitBallFunctions X :=
  ⟨Complex.continuous_conj.measurable.comp ha.1, fun x => by simpa using ha.2 x⟩

theorem inner_toLp_conj {f : X → ℂ} (hf : f ∈ unitBallFunctions X) (v : Lp ℂ 2 μ) :
    inner ℂ ((memLp_of_mem_unitBallFunctions (μ := μ) (conj_mem_unitBallFunctions hf)).toLp
      fun x => conj (f x)) v = ∫ x, f x * v x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_of_mem_unitBallFunctions (μ := μ)
    (conj_mem_unitBallFunctions hf))] with x hx
  rw [RCLike.inner_apply, hx, Complex.conj_conj, mul_comm]

theorem norm_toLp_le_one {a : X → ℂ} (ha : a ∈ unitBallFunctions X) :
    ‖(memLp_of_mem_unitBallFunctions (μ := μ) ha).toLp a‖ ≤ 1 := by
  rw [Lp.norm_toLp]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  refine (eLpNorm_le_of_ae_bound ha.1.aestronglyMeasurable (ae_of_all _ ha.2)).trans ?_
  simp

omit [IsProbabilityMeasure μ] in
theorem convex_halfSpace (b : Lp ℂ 2 μ) (c : ℝ) :
    Convex ℝ {v : Lp ℂ 2 μ | c ≤ (inner ℂ b v).re} := by
  intro v hv w hw θ κ hθ hκ hθκ
  simp only [Set.mem_ofPred_eq] at hv hw ⊢
  rw [inner_add_right, RCLike.real_smul_eq_coe_smul (K := ℂ) θ v,
    RCLike.real_smul_eq_coe_smul (K := ℂ) κ w, inner_smul_right, inner_smul_right,
    Complex.add_re]
  change c ≤ ((θ : ℂ) * inner ℂ b v).re + ((κ : ℂ) * inner ℂ b w).re
  rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  calc c = θ * c + κ * c := by rw [← add_mul, hθκ, one_mul]
    _ ≤ θ * (inner ℂ b v).re + κ * (inner ℂ b w).re :=
        add_le_add (mul_le_mul_of_nonneg_left hv hθ) (mul_le_mul_of_nonneg_left hw hκ)

omit [IsProbabilityMeasure μ] in
theorem isClosed_halfSpace (b : Lp ℂ 2 μ) (c : ℝ) :
    IsClosed {v : Lp ℂ 2 μ | c ≤ (inner ℂ b v).re} :=
  isClosed_le continuous_const
    (Complex.continuous_re.comp (continuous_const.inner continuous_id))

omit [IsProbabilityMeasure μ] in
theorem ae_norm_le_one_of_mem_closure {S : Set (X → ℂ)} (hS : S ⊆ unitBallFunctions X)
    {v : Lp ℂ 2 μ} (hv : v ∈ closure {w | ∃ a ∈ S, ∃ h : MemLp a 2 μ, w = h.toLp a}) :
    ∀ᵐ x ∂μ, ‖v x‖ ≤ 1 := by
  set g : X → ℝ := fun x => max (‖v x‖ - 1) 0 with hg
  have hgm : AEStronglyMeasurable g μ :=
    (((Lp.stronglyMeasurable v).measurable.norm.sub_const 1).max
      measurable_const).aestronglyMeasurable
  have hbound : ∀ ε : ℝ, 0 < ε → eLpNorm g 2 μ ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨_, ⟨a, ha, hma, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 hv ε hε
    have ha1 := hS ha
    refine le_of_lt (lt_of_le_of_lt ?_ (edist_lt_ofReal.2 hd))
    rw [Lp.edist_def]
    refine eLpNorm_mono_ae hgm ?_
    filter_upwards [MemLp.coeFn_toLp hma] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _), Pi.sub_apply, hx]
    refine max_le ?_ (norm_nonneg _)
    linarith [norm_sub_norm_le (v x) (a x), ha1.2 x]
  have h0 : eLpNorm g 2 μ = 0 := by
    by_contra hne
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.1 (pos_iff_ne_zero.2 hne)
    have hr' : 0 < r := ENNReal.ofReal_pos.1 hr0
    exact absurd (hbound r hr') (not_le.2 hr)
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num)).1 h0] with x hx
  have : max (‖v x‖ - 1) 0 = 0 := hx
  linarith [le_max_left (‖v x‖ - 1) 0]

end Hilbert

variable {Γ X : Type*} [AddCommGroup Γ] [AddAction Γ X] [MeasurableSpace X]
  [MeasurableConstVAdd Γ X] {μ : Measure X} [IsProbabilityMeasure μ]

def dualHullLp (μ : Measure X) (H : AddSubgroup Γ) [Fintype H] (s : ℕ) : Set (Lp ℂ 2 μ) :=
  {v | ∃ a ∈ convexHull ℝ (dualFunctions (X := X) H s), ∃ h : MemLp a 2 μ, v = h.toLp a}

omit [IsProbabilityMeasure μ] [MeasurableConstVAdd Γ X] in
theorem convex_dualHullLp (H : AddSubgroup Γ) [Fintype H] (s : ℕ) :
    Convex ℝ (dualHullLp μ H s) := by
  rintro _ ⟨a, ha, hma, rfl⟩ _ ⟨b, hb, hmb, rfl⟩ θ κ hθ hκ hθκ
  refine ⟨θ • a + κ • b, convex_convexHull ℝ _ ha hb hθ hκ hθκ,
    (hma.const_smul θ).add (hmb.const_smul κ), ?_⟩
  rw [MemLp.toLp_add, MemLp.toLp_const_smul, MemLp.toLp_const_smul]
  exacts [hma.const_smul θ, hmb.const_smul κ]

omit [IsProbabilityMeasure μ] in
theorem dualHullLp_anti {H K : AddSubgroup Γ} [Fintype H] [Fintype K] (hHK : H ≤ K) (s : ℕ) :
    dualHullLp μ K s ⊆ dualHullLp μ H s := by
  rintro _ ⟨a, ha, hma, rfl⟩
  exact ⟨a, convexHull_dualFunctions_anti hHK s ha, hma, rfl⟩

theorem norm_le_one_of_mem_closure_dualHullLp (H : AddSubgroup Γ) [Fintype H] (s : ℕ)
    {v : Lp ℂ 2 μ} (hv : v ∈ closure (dualHullLp μ H s)) : ‖v‖ ≤ 1 := by
  have hsub : dualHullLp μ H s ⊆ closedBall 0 1 := by
    rintro _ ⟨a, ha, hma, rfl⟩
    exact mem_closedBall_zero_iff.2 (norm_toLp_le_one (convexHull_dualFunctions_subset H s ha))
  exact mem_closedBall_zero_iff.1 (closure_minimal hsub isClosed_closedBall hv)

theorem exists_isDualLimit_le_re_integral [VAddInvariantMeasure Γ X μ] (E : ℕ → AddSubgroup Γ)
    [∀ n, Fintype (E n)] (hE : Monotone E) (t : ℕ) {f : X → ℂ}
    (hf : f ∈ unitBallFunctions X) :
    ∃ u ∈ unitBallFunctions X, (∀ n, IsDualLimit μ (E n) (t + 1) u) ∧
      Statements.ghkPow (Γ := Γ) μ (t + 1) f ≤ (∫ x, f x * u x ∂μ).re := by
  set c := Statements.ghkPow (Γ := Γ) μ (t + 1) f with hc
  set b : Lp ℂ 2 μ := (memLp_of_mem_unitBallFunctions (μ := μ)
    (conj_mem_unitBallFunctions hf)).toLp fun x => conj (f x) with hb
  set K : ℕ → Set (Lp ℂ 2 μ) := fun n =>
    closure (dualHullLp μ (E n) (t + 1)) ∩ {v | c ≤ (inner ℂ b v).re} with hK
  have hKc : ∀ n, Convex ℝ (K n) := fun n =>
    (convex_dualHullLp _ _).closure.inter (convex_halfSpace b c)
  have hKcl : ∀ n, IsClosed (K n) := fun n => isClosed_closure.inter (isClosed_halfSpace b c)
  have hKanti : ∀ n m, n ≤ m → K m ⊆ K n := fun n m h =>
    Set.inter_subset_inter_left _ (closure_mono (dualHullLp_anti (hE h) _))
  have hKb : ∀ n, ∀ v ∈ K n, ‖v‖ ≤ 1 := fun n v hv =>
    norm_le_one_of_mem_closure_dualHullLp (E n) (t + 1) hv.1
  have hKne : ∀ n, (K n).Nonempty := by
    intro n
    have hD : dualFunction (E n) (fun (_ : Fin (t + 1) → Bool) => f) ∈
        dualFunctions (E n) (t + 1) :=
      ⟨fun _ => f, fun _ => hf.1, fun _ => hf.2, rfl⟩
    have hD1 := dualFunctions_subset_unitBallFunctions (E n) (t + 1) hD
    refine ⟨(memLp_of_mem_unitBallFunctions (μ := μ) hD1).toLp _,
      subset_closure ⟨_, subset_convexHull ℝ _ hD, _, rfl⟩, ?_⟩
    show c ≤ (inner ℂ b _).re
    rw [hb, inner_toLp_conj hf]
    have e : ∫ x, f x * ((memLp_of_mem_unitBallFunctions (μ := μ) hD1).toLp
        (dualFunction (E n) (fun (_ : Fin (t + 1) → Bool) => f))) x ∂μ =
        ∫ x, f x * dualFunction (E n) (fun (_ : Fin (t + 1) → Bool) => f) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_of_mem_unitBallFunctions (μ := μ) hD1)] with x hx
      rw [hx]
    rw [e, integral_mul_dualFunction_self (E n) hf.1 hf.2]
    exact ghkPow_le_cubeAverage (E n) t hf.1 hf.2
  have hmin : ∀ n, ∃ v ∈ K n, ∀ w ∈ K n, ‖v‖ ≤ ‖w‖ := by
    intro n
    obtain ⟨v, hv, h⟩ := exists_norm_eq_iInf_of_complete_convex (hKne n) (hKcl n).isComplete
      (hKc n) 0
    refine ⟨v, hv, fun w hw => ?_⟩
    have h2 : ‖(0 : Lp ℂ 2 μ) - v‖ ≤ ‖(0 : Lp ℂ 2 μ) - w‖ := by
      rw [h]
      exact ciInf_le ⟨0, by rintro _ ⟨y, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : K n)
    simpa using h2
  choose v hv hvmin using hmin
  set r : ℕ → ℝ := fun n => ‖v n‖ with hr
  have hrmono : Monotone r := fun n m h => hvmin n (v m) (hKanti n m h (hv m))
  have hr1 : ∀ n, r n ≤ 1 := fun n => hKb n (v n) (hv n)
  have hr0 : ∀ n, 0 ≤ r n := fun n => norm_nonneg _
  have hbdd : BddAbove (Set.range r) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hr1 n⟩
  set R := ⨆ n, r n with hR
  have hRt : Tendsto r atTop (𝓝 R) := tendsto_atTop_ciSup hrmono hbdd
  have hrR : ∀ n, r n ≤ R := fun n => le_ciSup hbdd n
  have hdist : ∀ n m, n ≤ m → dist (v n) (v m) ^ 2 ≤ 2 * (r m ^ 2 - r n ^ 2) := by
    intro n m h
    have hmid : (1 / 2 : ℝ) • v n + (1 / 2 : ℝ) • v m ∈ K n :=
      hKc n (hv n) (hKanti n m h (hv m)) (by norm_num) (by norm_num) (by norm_num)
    have h1 : r n ≤ ‖(1 / 2 : ℝ) • v n + (1 / 2 : ℝ) • v m‖ := hvmin n _ hmid
    rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    have h2 : (2 * r n) ^ 2 ≤ ‖v n + v m‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith [hr0 n]) (by linarith) 2
    have hp := parallelogram_law_with_norm ℂ (v n) (v m)
    rw [dist_eq_norm]
    simp only [hr] at h2 ⊢
    nlinarith
  set B : ℕ → ℝ := fun N => Real.sqrt (2 * (R ^ 2 - r N ^ 2)) with hB
  have hBd : ∀ n m N, N ≤ n → N ≤ m → dist (v n) (v m) ≤ B N := by
    have key : ∀ n m N, N ≤ n → n ≤ m → dist (v n) (v m) ≤ B N := by
      intro n m N hN hnm
      rw [← Real.sqrt_sq dist_nonneg]
      refine Real.sqrt_le_sqrt ((hdist n m hnm).trans ?_)
      have h1 := hrmono hN
      have h2 := hrR m
      nlinarith [hr0 N, hr0 n, hr0 m]
    intro n m N hn hm
    rcases le_total n m with h | h
    · exact key n m N hn h
    · rw [dist_comm]
      exact key m n N hm h
  have hBt : Tendsto B atTop (𝓝 0) := by
    have h : Tendsto (fun N => 2 * (R ^ 2 - r N ^ 2)) atTop (𝓝 (2 * (R ^ 2 - R ^ 2))) :=
      (tendsto_const_nhds.sub (hRt.pow 2)).const_mul 2
    have h' := h.sqrt
    simp only [sub_self, mul_zero, Real.sqrt_zero] at h'
    exact h'
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 B hBd hBt)
  have hwK : ∀ n, w ∈ K n := fun n =>
    (hKcl n).mem_of_tendsto hw (eventually_atTop.2 ⟨n, fun m hm => hKanti n m hm (hv m)⟩)
  have hwb : ∀ᵐ x ∂μ, ‖w x‖ ≤ 1 :=
    ae_norm_le_one_of_mem_closure (convexHull_dualFunctions_subset (E 0) (t + 1)) (hwK 0).1
  set u : X → ℂ := fun x => radialRetraction (w x) with hu
  have hu_ae : u =ᵐ[μ] w := by
    filter_upwards [hwb] with x hx
    exact radialRetraction_of_norm_le hx
  refine ⟨u, ⟨continuous_radialRetraction.measurable.comp (Lp.stronglyMeasurable w).measurable,
    fun x => norm_radialRetraction_le _⟩, fun n ε hε => ?_, ?_⟩
  · obtain ⟨_, ⟨a, ha, hma, rfl⟩, hd⟩ := Metric.mem_closure_iff.1 (hwK n).1 ε hε
    refine ⟨a, ha, ?_⟩
    have e : eLpNorm (u - a) 2 μ = edist w (hma.toLp a) := by
      rw [Lp.edist_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hu_ae, MemLp.coeFn_toLp hma] with x h1 h2
      simp only [Pi.sub_apply, h1, h2]
    rw [e]
    exact edist_lt_ofReal.2 hd
  · have h := (hwK 0).2
    simp only [Set.mem_ofPred_eq] at h
    rw [hb, inner_toLp_conj hf] at h
    have e : ∫ x, f x * w x ∂μ = ∫ x, f x * u x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hu_ae] with x hx
      rw [hx]
    rw [← e]
    exact h

end B0182

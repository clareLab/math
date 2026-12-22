module

public import B0049.Gaussian.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}

noncomputable def supportFun (x : Fin k → E) (g : E) : ℝ := ⨆ i, ⟪x i, g⟫

def normalCone (x : Fin k → E) (p : E) : Set E := {g | ∀ i, ⟪x i, g⟫ ≤ ⟪p, g⟫}

noncomputable def perturbPoint (x : Fin k → E) (p u : E) (s : ℝ) : Fin k → E :=
  fun i ↦ if x i = p then x i + s • u else x i

theorem inner_le_supportFun (x : Fin k → E) (g : E) (i : Fin k) : ⟪x i, g⟫ ≤ supportFun x g :=
  le_ciSup (Set.finite_range fun i ↦ ⟪x i, g⟫).bddAbove i

theorem supportFun_eq_sup' [NeZero k] (x : Fin k → E) (g : E) :
    supportFun x g = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪x i, g⟫ :=
  (Finset.sup'_univ_eq_ciSup _).symm

theorem supportFun_le_iff [NeZero k] (x : Fin k → E) (g : E) (t : ℝ) :
    supportFun x g ≤ t ↔ ∀ i, ⟪x i, g⟫ ≤ t := by
  rw [supportFun_eq_sup', Finset.sup'_le_iff]
  simp

theorem continuous_supportFun [NeZero k] (x : Fin k → E) : Continuous (supportFun x) := by
  rw [show supportFun x = fun g ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪x i, g⟫ from
    funext (supportFun_eq_sup' x)]
  exact Continuous.finset_sup'_apply _ fun i _ ↦ continuous_const.inner continuous_id

theorem isClosed_normalCone (x : Fin k → E) (p : E) : IsClosed (normalCone x p) := by
  have : normalCone x p = ⋂ i, {g | ⟪x i, g⟫ ≤ ⟪p, g⟫} := by
    ext g
    simp [normalCone]
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_le (continuous_const.inner continuous_id)
    (continuous_const.inner continuous_id)

theorem convex_normalCone (x : Fin k → E) (p : E) : Convex ℝ (normalCone x p) := by
  intro g hg h hh a b ha hb _
  simp only [normalCone, mem_ofPred_eq] at hg hh ⊢
  intro i
  rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left (hg i) ha, mul_le_mul_of_nonneg_left (hh i) hb]

theorem smul_mem_normalCone {x : Fin k → E} {p g : E} (hg : g ∈ normalCone x p) {t : ℝ}
    (ht : 0 ≤ t) : t • g ∈ normalCone x p := by
  simp only [normalCone, mem_ofPred_eq] at hg ⊢
  intro i
  rw [real_inner_smul_right, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hg i) ht

theorem supportFun_eq_of_mem_normalCone [NeZero k] {x : Fin k → E} {p g : E}
    (hp : ∃ i, x i = p) (hg : g ∈ normalCone x p) : supportFun x g = ⟪p, g⟫ := by
  obtain ⟨i, rfl⟩ := hp
  exact le_antisymm ((supportFun_le_iff _ _ _).2 hg) (inner_le_supportFun x g i)

theorem inner_perturbPoint (x : Fin k → E) (p u : E) (s : ℝ) (i : Fin k) (g : E) :
    ⟪perturbPoint x p u s i, g⟫ = ⟪x i, g⟫ + if x i = p then s * ⟪u, g⟫ else 0 := by
  unfold perturbPoint
  split_ifs <;> simp [inner_add_left, real_inner_smul_left]

theorem perturbPoint_zero (x : Fin k → E) (p u : E) : perturbPoint x p u 0 = x := by
  ext1 i
  simp [perturbPoint]

theorem abs_supportFun_perturbPoint_sub [NeZero k] (x : Fin k → E) (p u : E) (s s' : ℝ)
    (g : E) : |supportFun (perturbPoint x p u s) g - supportFun (perturbPoint x p u s') g| ≤
      |s - s'| * |⟪u, g⟫| := by
  have key : ∀ s s' : ℝ, supportFun (perturbPoint x p u s) g ≤
      supportFun (perturbPoint x p u s') g + |s - s'| * |⟪u, g⟫| := by
    intro s s'
    rw [supportFun_le_iff]
    intro i
    have h := inner_le_supportFun (perturbPoint x p u s') g i
    rw [inner_perturbPoint] at h ⊢
    split_ifs at h ⊢
    · have : (s - s') * ⟪u, g⟫ ≤ |s - s'| * |⟪u, g⟫| := by
        rw [← abs_mul]
        exact le_abs_self _
      linarith
    · have := mul_nonneg (abs_nonneg (s - s')) (abs_nonneg ⟪u, g⟫)
      linarith
  rw [abs_sub_le_iff]
  constructor
  · linarith [key s s']
  · have h2 := key s' s
    rw [abs_sub_comm s' s] at h2
    linarith

theorem eventually_supportFun_perturbPoint [NeZero k] {x : Fin k → E} {p : E}
    (hp : ∃ i, x i = p) (u g : E) (hg : ∀ i l, x i ≠ x l → ⟪x i, g⟫ ≠ ⟪x l, g⟫) :
    ∀ᶠ s in 𝓝 (0 : ℝ), supportFun (perturbPoint x p u s) g =
      supportFun x g + s * (normalCone x p).indicator (fun g ↦ ⟪u, g⟫) g := by
  obtain ⟨i0, hi0⟩ := hp
  have hne : ∀ l, x l ≠ p → ⟪x l, g⟫ ≠ ⟪p, g⟫ := fun l hl ↦ by
    have := hg l i0 (by rw [hi0]; exact hl)
    rwa [hi0] at this
  have hsep : ∀ l, ∀ᶠ s in 𝓝 (0 : ℝ), x l ≠ p → |s * ⟪u, g⟫| < |⟪p, g⟫ - ⟪x l, g⟫| := by
    intro l
    by_cases hl : x l = p
    · exact Eventually.of_forall fun s h ↦ absurd hl h
    · have hpos : 0 < |⟪p, g⟫ - ⟪x l, g⟫| := abs_pos.2 (sub_ne_zero.2 (hne l hl).symm)
      have hc : Tendsto (fun s : ℝ ↦ |s * ⟪u, g⟫|) (𝓝 0) (𝓝 0) := by
        have : Continuous fun s : ℝ ↦ |s * ⟪u, g⟫| := by fun_prop
        simpa using this.tendsto 0
      filter_upwards [hc.eventually (eventually_lt_nhds hpos)] with s hs _ using hs
  filter_upwards [Filter.eventually_all.2 hsep] with s hs
  by_cases hgK : g ∈ normalCone x p
  · rw [indicator_of_mem hgK, supportFun_eq_of_mem_normalCone ⟨i0, hi0⟩ hgK]
    apply le_antisymm
    · rw [supportFun_le_iff]
      intro l
      rw [inner_perturbPoint]
      split_ifs with hl
      · exact le_of_eq (by rw [hl])
      · have h4 : ⟪x l, g⟫ < ⟪p, g⟫ := lt_of_le_of_ne (hgK l) (hne l hl)
        have h3 := hs l hl
        rw [abs_of_pos (sub_pos.2 h4)] at h3
        linarith [neg_abs_le (s * ⟪u, g⟫)]
    · have h5 := inner_le_supportFun (perturbPoint x p u s) g i0
      rw [inner_perturbPoint, ite_eq_left hi0, hi0] at h5
      exact h5
  · rw [indicator_of_notMem hgK, mul_zero, add_zero]
    obtain ⟨l, hl⟩ : ∃ l, ⟪p, g⟫ < ⟪x l, g⟫ := by
      by_contra hcon
      push Not at hcon
      exact hgK hcon
    have hlp : x l ≠ p := fun h ↦ by
      rw [h] at hl
      exact lt_irrefl _ hl
    have h3 := hs l hlp
    rw [abs_of_neg (sub_neg.2 hl)] at h3
    have hjs : ⟪p, g⟫ + s * ⟪u, g⟫ < ⟪x l, g⟫ := by linarith [le_abs_self (s * ⟪u, g⟫)]
    apply le_antisymm
    · rw [supportFun_le_iff]
      intro m
      rw [inner_perturbPoint]
      split_ifs with hm
      · rw [hm]
        exact (hjs.trans_le (inner_le_supportFun x g l)).le
      · rw [add_zero]
        exact inner_le_supportFun x g m
    · rw [supportFun_le_iff]
      intro m
      have hl' := inner_le_supportFun (perturbPoint x p u s) g l
      rw [inner_perturbPoint, ite_eq_right hlp, add_zero] at hl'
      by_cases hm : x m = p
      · rw [hm]
        linarith
      · have h6 := inner_le_supportFun (perturbPoint x p u s) g m
        rw [inner_perturbPoint, ite_eq_right hm, add_zero] at h6
        exact h6

theorem hasDerivAt_comp_supportFun_perturbPoint {G G' : ℝ → ℝ}
    (hG : ∀ y, HasDerivAt G (G' y) y) [NeZero k] {x : Fin k → E} {p : E} (hp : ∃ i, x i = p)
    (u g : E) (hg : ∀ i l, x i ≠ x l → ⟪x i, g⟫ ≠ ⟪x l, g⟫) :
    HasDerivAt (fun s ↦ G (supportFun (perturbPoint x p u s) g))
      (G' (supportFun x g) * (normalCone x p).indicator (fun g ↦ ⟪u, g⟫) g) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ supportFun x g +
      s * (normalCone x p).indicator (fun g ↦ ⟪u, g⟫) g)
      ((normalCone x p).indicator (fun g ↦ ⟪u, g⟫) g) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      ((normalCone x p).indicator (fun g ↦ ⟪u, g⟫) g)).const_add (supportFun x g)
  have h2 := (hG (supportFun x g + 0 * (normalCone x p).indicator (fun g ↦ ⟪u, g⟫) g)).comp 0 h1
  simp only [zero_mul, add_zero] at h2
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [eventually_supportFun_perturbPoint hp u g hg] with s hs
  simp only [Function.comp_apply]
  rw [hs]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ae_inner_ne_of_ne (x : Fin k → E) :
    ∀ᵐ g ∂stdGaussian E, ∀ i l, x i ≠ x l → ⟪x i, g⟫ ≠ ⟪x l, g⟫ := by
  filter_upwards [ae_inner_ne_zero (v := fun q : {q : Fin k × Fin k // x q.1 ≠ x q.2} ↦
    x q.1.1 - x q.1.2) fun q ↦ sub_ne_zero.2 q.2] with g hg i l hil heq
  exact hg ⟨(i, l), hil⟩ (by simp only [inner_sub_left, heq, sub_self])

theorem integral_eq_sum_normalCone [NeZero k] [DecidableEq E] (x : Fin k → E) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) :
    ∫ g, f g ∂stdGaussian E =
      ∑ y ∈ Finset.univ.image x, ∫ g in normalCone x y, f g ∂stdGaussian E := by
  set P := Finset.univ.image x
  have hcover : (⋃ y : P, normalCone x y) = univ := by
    ext g
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun l ↦ ⟪x l, g⟫)
      Finset.univ_nonempty
    exact ⟨⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩, fun l ↦ hi l (Finset.mem_univ l)⟩
  have hdisj : Pairwise fun y y' : P ↦
      AEDisjoint (stdGaussian E) (normalCone x y) (normalCone x y') := by
    intro y y' hne
    show stdGaussian E (normalCone x y ∩ normalCone x y') = 0
    refine measure_mono_null (fun g hg ↦ ?_)
      (stdGaussian_inner_eq_zero (sub_ne_zero.2 (Subtype.coe_injective.ne hne)))
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 y.2
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 y'.2
    have h1 := hg.1 l
    have h2 := hg.2 i
    rw [hl] at h1
    rw [hi] at h2
    show ⟪(y : E) - y', g⟫ = 0
    rw [inner_sub_left]
    linarith
  have h := integral_iUnion_ae (μ := stdGaussian E) (f := f)
    (fun y : P ↦ (isClosed_normalCone x y).measurableSet.nullMeasurableSet) hdisj
    (by rw [hcover]; exact hf.integrableOn)
  rw [hcover, Measure.restrict_univ, tsum_fintype] at h
  rw [h]
  exact Finset.sum_coe_sort P fun y ↦ ∫ g in normalCone x y, f g ∂stdGaussian E

end B0049

module

public import B0207.Base.Heisenberg.Convolution
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace B0207

open MeasureTheory Set Function

def heisenbergBox (a b : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Icc (-a) a ×ˢ (Icc (-a) a ×ˢ Icc (-b) b)

theorem mem_heisenbergBox {a b : ℝ} {g : ℝ × ℝ × ℝ} :
    g ∈ heisenbergBox a b ↔ |g.1| ≤ a ∧ |g.2.1| ≤ a ∧ |g.2.2| ≤ b := by
  simp only [heisenbergBox, mem_prod, mem_Icc, abs_le]

theorem isCompact_heisenbergBox (a b : ℝ) : IsCompact (heisenbergBox a b) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem measurableSet_heisenbergBox (a b : ℝ) : MeasurableSet (heisenbergBox a b) :=
  measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

theorem heisenbergBox_mono {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    heisenbergBox a b ⊆ heisenbergBox a' b' := fun g hg => by
  rw [mem_heisenbergBox] at hg ⊢
  exact ⟨hg.1.trans ha, hg.2.1.trans ha, hg.2.2.trans hb⟩

theorem realHeisenbergMul_mem_heisenbergBox {a b c d : ℝ} {g k : ℝ × ℝ × ℝ}
    (hg : g ∈ heisenbergBox a b) (hk : k ∈ heisenbergBox c d) :
    realHeisenbergMul g k ∈ heisenbergBox (a + c) (b + d + a * c) := by
  rw [mem_heisenbergBox] at hg hk ⊢
  obtain ⟨g1, g2, g3⟩ := hg
  obtain ⟨k1, k2, k3⟩ := hk
  have ha : 0 ≤ a := (abs_nonneg _).trans g1
  have e1 : |g.1 * k.2.1| ≤ a * c := by
    rw [abs_mul]
    exact mul_le_mul g1 k2 (abs_nonneg _) ha
  have e2 : |g.2.1 * k.1| ≤ a * c := by
    rw [abs_mul]
    exact mul_le_mul g2 k1 (abs_nonneg _) ha
  simp only [realHeisenbergMul]
  refine ⟨(abs_add_le _ _).trans (add_le_add g1 k1), (abs_add_le _ _).trans (add_le_add g2 k2),
    ?_⟩
  rw [abs_le] at g3 k3 e1 e2 ⊢
  constructor <;> linarith [g3.1, g3.2, k3.1, k3.2, e1.1, e1.2, e2.1, e2.2]

theorem horizontalPoint_smul_mem_heisenbergBox {s t : ℝ} {v : ℝ × ℝ} (ht : |t| ≤ 1)
    (h1 : |v.1| ≤ s) (h2 : |v.2| ≤ s) : horizontalPoint (t • v) ∈ heisenbergBox s 0 := by
  rw [mem_heisenbergBox]
  simp only [horizontalPoint, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_zero, le_refl,
    and_true, abs_mul]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) ht).trans h1,
    (mul_le_of_le_one_left (abs_nonneg _) ht).trans h2⟩

theorem horizontalPoint_mem_heisenbergBox {s : ℝ} {v : ℝ × ℝ} (h1 : |v.1| ≤ s) (h2 : |v.2| ≤ s) :
    horizontalPoint v ∈ heisenbergBox s 0 := by
  have h := horizontalPoint_smul_mem_heisenbergBox (t := 1) (by norm_num) h1 h2
  rwa [one_smul] at h

theorem realHeisenbergMul_mem_heisenbergBox_double {R : ℝ} {x h : ℝ × ℝ × ℝ}
    (hx : x ∈ heisenbergBox R (R ^ 2)) (hh : h ∈ heisenbergBox R (2 * R ^ 2)) :
    realHeisenbergMul x h ∈ heisenbergBox (2 * R) (4 * R ^ 2) :=
  heisenbergBox_mono (le_of_eq (by ring)) (le_of_eq (by ring))
    (realHeisenbergMul_mem_heisenbergBox hx hh)

theorem volume_real_heisenbergBox {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (heisenbergBox a b) = 8 * a ^ 2 * b := by
  rw [measureReal_def, heisenbergBox, Measure.volume_eq_prod, Measure.prod_prod,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  ring

theorem setIntegral_comp_realHeisenbergMul_le {m : ℝ × ℝ × ℝ → ℝ} (hm : Continuous m)
    (hm0 : ∀ y, 0 ≤ m y) {R : ℝ} {h : ℝ × ℝ × ℝ} (hh : h ∈ heisenbergBox R (2 * R ^ 2)) :
    ∫ x in heisenbergBox R (R ^ 2), m (realHeisenbergMul x h) ≤
      ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m y := by
  rw [← integral_indicator (measurableSet_heisenbergBox _ _),
    ← integral_indicator (measurableSet_heisenbergBox _ _)]
  have e := integral_realHeisenbergMul_right h
    (fun y => (heisenbergBox R (R ^ 2)).indicator (fun x => m (realHeisenbergMul x h))
      (realHeisenbergMul y (-h)))
  simp only [realHeisenbergMul_neg_right] at e
  rw [e]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_)
    ((integrable_indicator_iff (measurableSet_heisenbergBox _ _)).2
      (hm.continuousOn.integrableOn_compact (isCompact_heisenbergBox _ _)))
    (Filter.Eventually.of_forall fun y => ?_)
  · exact indicator_nonneg (fun x _ => hm0 _) _
  · dsimp only
    by_cases hy : realHeisenbergMul y (-h) ∈ heisenbergBox R (R ^ 2)
    · have hy' : y ∈ heisenbergBox (2 * R) (4 * R ^ 2) := by
        have := realHeisenbergMul_mem_heisenbergBox_double hy hh
        rwa [realHeisenbergMul_neg_mul] at this
      simp only [indicator_of_mem hy, indicator_of_mem hy', realHeisenbergMul_neg_mul, le_refl]
    · rw [indicator_of_notMem hy]
      exact indicator_nonneg (fun x _ => hm0 _) _

theorem continuous_intervalIntegral_comp {m : ℝ × ℝ × ℝ → ℝ} (hm : Continuous m)
    {h : ℝ → ℝ × ℝ × ℝ} (hh : Continuous h) :
    Continuous fun x => ∫ τ in (0 : ℝ)..1, m (realHeisenbergMul x (h τ)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x τ => m (realHeisenbergMul x (h τ)))
    (hm.comp (continuous_realHeisenbergMul.comp (continuous_fst.prodMk (hh.comp continuous_snd))))
    0 1

theorem setIntegral_intervalIntegral_le {m : ℝ × ℝ × ℝ → ℝ} (hm : Continuous m)
    (hm0 : ∀ y, 0 ≤ m y) {h : ℝ → ℝ × ℝ × ℝ} (hh : Continuous h) {R : ℝ}
    (hhR : ∀ τ ∈ Icc (0 : ℝ) 1, h τ ∈ heisenbergBox R (2 * R ^ 2)) :
    ∫ x in heisenbergBox R (R ^ 2), (∫ τ in (0 : ℝ)..1, m (realHeisenbergMul x (h τ))) ≤
      ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m y := by
  have hc : Continuous (uncurry fun (τ : ℝ) (x : ℝ × ℝ × ℝ) => m (realHeisenbergMul x (h τ))) :=
    hm.comp (continuous_realHeisenbergMul.comp (continuous_snd.prodMk (hh.comp continuous_fst)))
  have hint : Integrable (uncurry fun (τ : ℝ) (x : ℝ × ℝ × ℝ) => m (realHeisenbergMul x (h τ)))
      ((volume.restrict (uIoc 0 1)).prod (volume.restrict (heisenbergBox R (R ^ 2)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine (hc.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_heisenbergBox R (R ^ 2)))).mono_set ?_
    exact prod_mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self) subset_rfl
  rw [← intervalIntegral_integral_swap hint]
  calc (∫ τ in (0 : ℝ)..1, ∫ x in heisenbergBox R (R ^ 2), m (realHeisenbergMul x (h τ))) ≤
        ∫ τ in (0 : ℝ)..1, ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m y := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
          fun τ hτ => setIntegral_comp_realHeisenbergMul_le hm hm0 (hhR τ hτ)
        have hi := hint.integral_prod_left
        rw [uIoc_of_le zero_le_one] at hi
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi
    _ = ∫ y in heisenbergBox (2 * R) (4 * R ^ 2), m y := by
        rw [intervalIntegral.integral_const, sub_zero, one_smul]

end B0207

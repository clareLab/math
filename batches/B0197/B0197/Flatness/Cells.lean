module

public import B0197.Flatness.Oscillation
public import B0197.Product.ProductEstimate
public import B0197.Heis.Covering
public import B0197.Heis.LatticeCount
public import Mathlib.Data.Nat.Nth

@[expose] public section

namespace B0197

open Statements MeasureTheory Filter Topology

noncomputable section

variable {k : ℕ}

def supportRadius (k : ℕ) : ℝ := sSup (heisDist 1 '' layerSupport k)

theorem heisDist_one_le_supportRadius (hk : 0 < k) {u : Heis k} (hu : u ∈ layerSupport k) :
    heisDist 1 u ≤ supportRadius k := by
  have : Fact (0 < k) := ⟨hk⟩
  exact le_csSup ((isCompact_layerSupport hk).image continuous_heisDist_one).bddAbove ⟨u, hu, rfl⟩

theorem one_mem_layerSupport : (1 : Heis k) ∈ layerSupport k := by
  refine ⟨(1, 0), Set.mk_mem_prod ?_ (Metric.mem_closedBall_self (by norm_num)), ?_⟩
  · show heisDist 1 1 ≤ 1 / 8
    rw [heisDist_self]
    norm_num
  · show (1 : Heis k) * (coordinatePoint 0)⁻¹ = 1
    rw [show coordinatePoint (0 : CoordinateSpace k) = 1 from rfl, inv_one, mul_one]

def cellRadius (k : ℕ) : ℝ := supportRadius k + √(2 * k) + 4

theorem cellRadius_nonneg (hk : 0 < k) : 0 ≤ cellRadius k := by
  have h := heisDist_one_le_supportRadius hk (one_mem_layerSupport (k := k))
  rw [heisDist_self] at h
  unfold cellRadius
  positivity

def cellCount (k : ℕ) : ℝ := (3 * cellRadius k + 1) ^ (2 * k + 2)

theorem cellCount_nonneg (hk : 0 < k) : 0 ≤ cellCount k := by
  have := cellRadius_nonneg hk
  unfold cellCount
  positivity

abbrev CellIndex (k : ℕ) := ℤ × ((Fin k → ℤ) × (Fin k → ℤ) × ℤ)

def cellCode : CellIndex k → ℕ := Classical.choose (Countable.exists_injective_nat (CellIndex k))

theorem cellCode_injective : Function.Injective (cellCode (k := k)) :=
  Classical.choose_spec (Countable.exists_injective_nat (CellIndex k))

def cellCenter (q : CellIndex k) : Heis k := dilation (scale q.1) (polar q.2.1 q.2.2.1 q.2.2.2)

def cellBall (q : CellIndex k) : Set (Heis k) :=
  {z | heisDist z (cellCenter q) ≤ cellRadius k * scale q.1}

def cellEnergy (a : Test k) (q : CellIndex k) : ℝ := ∫ z in cellBall q, a q.1 z ^ 2

theorem measurableSet_cellBall (hk : 0 < k) (q : CellIndex k) : MeasurableSet (cellBall q) := by
  have : Fact (0 < k) := ⟨hk⟩
  have e : cellBall q = Metric.closedBall (cellCenter q) (cellRadius k * scale q.1) := rfl
  rw [e]
  exact Metric.isClosed_closedBall.measurableSet

theorem cellEnergy_nonneg (a : Test k) (q : CellIndex k) : 0 ≤ cellEnergy a q :=
  integral_nonneg fun _ => sq_nonneg _

theorem polar_injective {a b a' b' : Fin k → ℤ} {s s' : ℤ} (h : polar a b s = polar a' b' s') :
    (a, b, s) = (a', b', s') := by
  have hx : a = a' := funext fun i => by
    have := congrArg (fun g : Heis k => g.x i) h
    simpa [polar] using this
  have hy : b = b' := funext fun i => by
    have := congrArg (fun g : Heis k => g.y i) h
    simpa [polar] using this
  subst hx
  subst hy
  have h2 := congrArg Heis.t h
  simp only [polar] at h2
  have h3 : (s : ℝ) = s' := by linarith
  rw [Int.cast_inj.1 h3]

theorem sum_indicator_cellBall_le (hk : 0 < k) (i : ℤ) (S : Finset (CellIndex k))
    (hS : ∀ q ∈ S, q.1 = i) (z : Heis k) :
    ∑ q ∈ S, (cellBall q).indicator (fun _ => (1 : ℝ)) z ≤ cellCount k := by
  classical
  have : Fact (0 < k) := ⟨hk⟩
  simp only [Set.indicator_apply]
  rw [Finset.sum_boole]
  set T := S.filter fun q => z ∈ cellBall q
  have hinj : Set.InjOn (fun q : CellIndex k => polar q.2.1 q.2.2.1 q.2.2.2) T := by
    intro q hq q' hq' hqq
    have h1 := polar_injective hqq
    have h2 : q.1 = q'.1 := by
      rw [hS q (Finset.mem_filter.1 hq).1, hS q' (Finset.mem_filter.1 hq').1]
    exact Prod.ext h2 h1
  rw [← Finset.card_image_of_injOn hinj]
  refine card_dilated_lattice_le hk (cellRadius_nonneg hk) (scale_pos i) z _ fun γ hγ => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hγ
  obtain ⟨hqS, hqz⟩ := Finset.mem_filter.1 hq
  refine ⟨polar_mem_lattice hk _ _ _, ?_⟩
  have h := hqz
  simp only [cellBall, cellCenter, Set.mem_ofPred_eq, hS q hqS] at h
  rw [heisDist_comm]
  exact h

theorem norm_sq_eq_integral (b : Lp ℝ 2 (volume : Measure (Heis k))) :
    ‖b‖ ^ 2 = ∫ z, b z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show inner ℝ (b z) (b z) = b z ^ 2
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

theorem sum_cellEnergy_fiber_le (hk : 0 < k) (a : Test k) (S : Finset (CellIndex k)) (i : ℤ) :
    ∑ q ∈ S with q.1 = i, cellEnergy a q ≤ cellCount k * ‖a i‖ ^ 2 := by
  have hint : Integrable (fun z => a i z ^ 2) := (Lp.memLp (a i)).integrable_sq
  have e1 : ∀ q ∈ S.filter (fun q => q.1 = i), cellEnergy a q =
      ∫ z, (cellBall q).indicator (fun z => a i z ^ 2) z := by
    intro q hq
    simp only [cellEnergy]
    rw [(Finset.mem_filter.1 hq).2, integral_indicator (measurableSet_cellBall hk q)]
  rw [Finset.sum_congr rfl e1, ← integral_finsetSum _ fun q _ =>
    hint.indicator (measurableSet_cellBall hk q), norm_sq_eq_integral, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun q _ =>
    hint.indicator (measurableSet_cellBall hk q)) (hint.const_mul _) fun z => ?_
  have h1 : ∑ q ∈ S with q.1 = i, (cellBall q).indicator (fun z => a i z ^ 2) z =
      (∑ q ∈ S with q.1 = i, (cellBall q).indicator (fun _ => (1 : ℝ)) z) * a i z ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : z ∈ cellBall q <;> simp [h]
  rw [h1]
  exact mul_le_mul_of_nonneg_right (sum_indicator_cellBall_le hk i _
    (fun q hq => (Finset.mem_filter.1 hq).2) z) (sq_nonneg _)

theorem sum_cellEnergy_le (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k)
    (S : Finset (CellIndex k)) : ∑ q ∈ S, cellEnergy a q ≤ cellCount k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := S.image Prod.fst)
    fun q hq => Finset.mem_image_of_mem _ hq]
  have hN := cellCount_nonneg hk
  calc ∑ i ∈ S.image Prod.fst, ∑ q ∈ S with q.1 = i, cellEnergy a q ≤
        ∑ i ∈ S.image Prod.fst, cellCount k * ‖a i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => sum_cellEnergy_fiber_le hk a S i
    _ ≤ ∑ i ∈ S.image Prod.fst ∪ a.support, cellCount k * ‖a i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun i _ _ => by positivity
    _ = ∑ i ∈ a.support, cellCount k * ‖a i‖ ^ 2 := by
        refine (Finset.sum_subset Finset.subset_union_right fun i _ hi => ?_).symm
        rw [Finsupp.notMem_support_iff.1 hi, norm_zero]
        ring
    _ = cellCount k * testNormSq a := by
        rw [← Finset.mul_sum]
        rfl
    _ ≤ cellCount k * 1 := mul_le_mul_of_nonneg_left (testNormSq_le_one hk ha) hN
    _ = cellCount k := mul_one _

theorem card_mul_le_cellCount (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k) {ε : ℝ}
    (S : Finset (CellIndex k)) (hS : ∀ q ∈ S, ε ≤ cellEnergy a q) :
    (S.card : ℝ) * ε ≤ cellCount k := by
  have h := Finset.sum_le_sum hS
  rw [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (sum_cellEnergy_le hk ha S)

theorem finite_setOf_le_cellEnergy (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k) {ε : ℝ}
    (hε : 0 < ε) :
    {q : CellIndex k | ε ≤ cellEnergy a q}.Finite := by
  by_contra h
  obtain ⟨S, hSsub, hcard⟩ := Set.Infinite.exists_subset_card_eq h (⌊cellCount k / ε⌋₊ + 1)
  have h1 := card_mul_le_cellCount hk ha S fun q hq => hSsub hq
  rw [hcard] at h1
  have h2 := Nat.lt_floor_add_one (cellCount k / ε)
  rw [div_lt_iff₀ hε] at h2
  push_cast at h1
  linarith

def codeSet (a : Test k) (ε : ℝ) : Set ℕ := cellCode '' {q | ε ≤ cellEnergy a q}

def listedCell (a : Test k) (ε : ℝ) (r : ℕ) : CellIndex k :=
  Function.invFun cellCode (Nat.nth (· ∈ codeSet a ε) r)

theorem exists_listedCell_eq (hk : 0 < k) {a : Test k} (ha : a ∈ testBall k) {ε : ℝ}
    (hε : 0 < ε) {q : CellIndex k} (hq : ε ≤ cellEnergy a q) :
    ∃ r : ℕ, (r : ℝ) * ε < cellCount k ∧ listedCell a ε r = q := by
  have hH := finite_setOf_le_cellEnergy hk ha hε
  have hf : (codeSet a ε).Finite := hH.image _
  obtain ⟨r, hr, hnth⟩ := Nat.exists_lt_card_finite_nth_eq (p := (· ∈ codeSet a ε)) hf
    (x := cellCode q) ⟨q, hq, rfl⟩
  refine ⟨r, ?_, ?_⟩
  · have hle : hf.toFinset.card ≤ hH.toFinset.card := by
      refine Finset.card_le_card_of_injOn (Function.invFun cellCode) (fun u hu => ?_)
        fun u hu u' hu' huu => ?_
      · obtain ⟨q', hq', rfl⟩ := hf.mem_toFinset.1 hu
        rw [Finset.mem_coe, hH.mem_toFinset, Function.leftInverse_invFun cellCode_injective q']
        exact hq'
      · obtain ⟨q', -, rfl⟩ := hf.mem_toFinset.1 hu
        obtain ⟨q'', -, rfl⟩ := hf.mem_toFinset.1 hu'
        rw [Function.leftInverse_invFun cellCode_injective q',
          Function.leftInverse_invFun cellCode_injective q''] at huu
        rw [huu]
    have h1 := card_mul_le_cellCount hk ha hH.toFinset fun q' hq' => hH.mem_toFinset.1 hq'
    have h2 : (r : ℝ) < hH.toFinset.card := by exact_mod_cast hr.trans_le hle
    nlinarith
  · rw [listedCell, hnth, Function.leftInverse_invFun cellCode_injective q]

def listedSystem (b : ℕ → Test k) (s r : ℕ) (n : ℕ) : Heis k × ℤ :=
  (cellCenter (listedCell (b n) (1 / ((s : ℝ) + 1)) r),
    -(listedCell (b n) (1 / ((s : ℝ) + 1)) r).1)

theorem exists_cell_layerComponent_sq_le (hk : 0 < k) (p : (Fin k → ℝ) × (Fin k → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Test k) (i : ℤ) (ζ : Heis k), ∃ q : CellIndex k, q.1 = i ∧
      heisDist (cellCenter q) ζ ≤ (√(2 * k) + 4) * scale i ∧
        layerComponent i p (a i) ζ ^ 2 ≤ C * cellEnergy a q := by
  obtain ⟨C, hC0, hC⟩ := layerComponent_sq_le hk p
  refine ⟨C, hC0, fun a i ζ => ?_⟩
  have hs := scale_pos i
  obtain ⟨γ, hγ, hd⟩ := exists_lattice_near hk (dilation (scale i)⁻¹ ζ)
  obtain ⟨u, v, t, rfl⟩ := exists_polar_of_mem_lattice hγ
  have hc : heisDist (cellCenter ((i, u, v, t) : CellIndex k)) ζ ≤ (√(2 * k) + 4) * scale i := by
    have e : heisDist (dilation (scale i) (polar u v t)) ζ =
        scale i * heisDist (polar u v t) (dilation (scale i)⁻¹ ζ) := by
      rw [← heisDist_dilation hk hs, dilation_dilation, mul_inv_cancel₀ hs.ne', dilation_one_left]
    show heisDist (dilation (scale i) (polar u v t)) ζ ≤ _
    rw [e, mul_comm _ (scale i)]
    exact mul_le_mul_of_nonneg_left hd hs.le
  refine ⟨(i, u, v, t), rfl, hc, (hC i (a i) ζ).trans (mul_le_mul_of_nonneg_left ?_ hC0)⟩
  have hint := (Lp.memLp (a i)).integrable_sq
  have hB := measurableSet_cellBall hk ((i, u, v, t) : CellIndex k)
  show _ ≤ ∫ z in cellBall ((i, u, v, t) : CellIndex k), a i z ^ 2
  rw [← integral_indicator hB]
  refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg
    (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)) (hint.indicator hB)
    (ae_of_all _ fun z => ?_)
  by_cases hz : chart (scale i) ζ z ∈ layerSupport k
  · have hzB : z ∈ cellBall ((i, u, v, t) : CellIndex k) := by
      have h1 := heisDist_one_le_supportRadius hk hz
      rw [heisDist_one_chart hk hs, inv_mul_le_iff₀ hs] at h1
      show heisDist z (cellCenter ((i, u, v, t) : CellIndex k)) ≤ cellRadius k * scale i
      have h3 := heisDist_triangle hk z ζ (cellCenter ((i, u, v, t) : CellIndex k))
      rw [heisDist_comm ζ] at h3
      unfold cellRadius
      nlinarith
    simp [hz, hzB]
  · have h0 : (layerSupport k).indicator (fun _ => (1 : ℝ)) (chart (scale i) ζ z) = 0 :=
      Set.indicator_of_notMem hz _
    dsimp only
    rw [h0, zero_mul]
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) z

end

end B0197

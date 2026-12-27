module

public import B0142.CorrelationInequality.Inequality
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

namespace B0142

open MeasureTheory ProbabilityTheory Real Matrix Set Filter Topology WithLp
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ}

theorem isClosed_slabs {α : Type*} (w : α → EuclideanSpace ℝ (Fin d)) (c : α → ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin d) | ∀ n, |⟪w n, x⟫| ≤ c n} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_le (continuous_const.inner continuous_id).abs
    continuous_const

theorem stdGaussian_slabs {N : ℕ} (w w' : Fin N → EuclideanSpace ℝ (Fin d)) (c c' : Fin N → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hc' : ∀ n, 0 ≤ c' n) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {x | ∀ n, |⟪w n, x⟫| ≤ c n} *
        stdGaussian (EuclideanSpace ℝ (Fin d)) {x | ∀ n, |⟪w' n, x⟫| ≤ c' n} ≤
      stdGaussian (EuclideanSpace ℝ (Fin d))
        ({x | ∀ n, |⟪w n, x⟫| ≤ c n} ∩ {x | ∀ n, |⟪w' n, x⟫| ≤ c' n}) := by
  set A : Matrix (Fin N ⊕ Fin N) (Fin d) ℝ :=
    Matrix.of fun i k ↦ Sum.elim (fun n ↦ w n k) (fun n ↦ w' n k) i
  set cc : Fin N ⊕ Fin N → ℝ := Sum.elim c c'
  have hcc : ∀ i, 0 ≤ cc i := by
    rintro (n | n)
    · exact hc n
    · exact hc' n
  have hinner : ∀ (v : EuclideanSpace ℝ (Fin d)) (y : Fin d → ℝ),
      ⟪v, toLp 2 y⟫ = ∑ k, v k * y k := by
    intro v y
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  have hA : ∀ (y : Fin d → ℝ) (n : Fin N), (A *ᵥ y) (Sum.inl n) = ⟪w n, toLp 2 y⟫ ∧
      (A *ᵥ y) (Sum.inr n) = ⟪w' n, toLp 2 y⟫ := by
    intro y n
    simp [A, mulVec, dotProduct, hinner]
  have hpre : ∀ (q : Fin N ⊕ Fin N → Prop),
      MeasurableSet {y : Fin d → ℝ | ∀ i, q i → |(A *ᵥ y) i| ≤ cc i} :=
    fun q ↦ measurableSet_abs_mulVec_le A q cc
  have hmapK : stdGaussian (EuclideanSpace ℝ (Fin d)) {x | ∀ n, |⟪w n, x⟫| ≤ c n} =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
        {y | ∀ i, Sum.isLeft i = true → |(A *ᵥ y) i| ≤ cc i} := by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
      (isClosed_slabs w c).measurableSet]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sum.forall, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.false_eq_true, false_implies, forall_const, implies_true, and_true]
    exact forall_congr' fun n ↦ by simp only [(hA y n).1, cc, Sum.elim_inl]
  have hmapL : stdGaussian (EuclideanSpace ℝ (Fin d)) {x | ∀ n, |⟪w' n, x⟫| ≤ c' n} =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
        {y | ∀ i, ¬ Sum.isLeft i = true → |(A *ᵥ y) i| ≤ cc i} := by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
      (isClosed_slabs w' c').measurableSet]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Sum.forall, Sum.isLeft_inl, Sum.isLeft_inr,
      Bool.false_eq_true, not_true_eq_false, not_false_eq_true, false_implies,
      forall_const, implies_true, true_and]
    exact forall_congr' fun n ↦ by simp only [(hA y n).2, cc, Sum.elim_inr]
  have hmapKL : stdGaussian (EuclideanSpace ℝ (Fin d))
      ({x | ∀ n, |⟪w n, x⟫| ≤ c n} ∩ {x | ∀ n, |⟪w' n, x⟫| ≤ c' n}) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) {y | ∀ i, |(A *ᵥ y) i| ≤ cc i} := by
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (PiLp.continuous_toLp 2 _).measurable
      ((isClosed_slabs w c).inter (isClosed_slabs w' c')).measurableSet]
    congr 1
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Sum.forall]
    exact and_congr (forall_congr' fun n ↦ by simp only [(hA y n).1, cc, Sum.elim_inl])
      (forall_congr' fun n ↦ by simp only [(hA y n).2, cc, Sum.elim_inr])
  rw [hmapK, hmapL, hmapKL]
  exact gaussian_correlation_boxes A (fun i ↦ Sum.isLeft i = true) hcc

theorem exists_obtuse_point {K : Set (EuclideanSpace ℝ (Fin d))} (hne : K.Nonempty)
    (hK : IsClosed K) (hKc : Convex ℝ K) (z : EuclideanSpace ℝ (Fin d)) :
    ∃ v ∈ K, ∀ w ∈ K, ⟪z - v, w - v⟫ ≤ 0 := by
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hKc z
  exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hKc hv).mp hmin⟩

theorem exists_slabs {K : Set (EuclideanSpace ℝ (Fin d))} (hne : K.Nonempty) (hK : IsClosed K)
    (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) :
    ∃ (w : ℕ → EuclideanSpace ℝ (Fin d)) (c : ℕ → ℝ), (∀ n, 0 ≤ c n) ∧
      K = {x | ∀ n, |⟪w n, x⟫| ≤ c n} := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := by
    obtain ⟨x, hx⟩ := hne
    have := hKc hx (hKs x hx) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simpa using this
  choose v hvK hv using fun z ↦ exists_obtuse_point hne hK hKc z
  refine ⟨fun n ↦ u n - v (u n), fun n ↦ ⟪u n - v (u n), v (u n)⟫, fun n ↦ ?_, ?_⟩
  · have := hv (u n) 0 h0
    simp only [zero_sub, inner_neg_right] at this
    linarith
  · ext x
    constructor
    · intro hx n
      rw [abs_le]
      constructor
      · have := hv (u n) (-x) (hKs x hx)
        simp only [inner_sub_right, inner_neg_right] at this
        linarith
      · have := hv (u n) x hx
        simp only [inner_sub_right] at this
        linarith
    · intro hx
      by_contra hxK
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl x hxK
      obtain ⟨n, hn⟩ := hu.exists_dist_lt x (half_pos hδ)
      have hwK := hvK (u n)
      have hxw : δ ≤ ‖x - v (u n)‖ := by
        refine le_of_not_gt fun h ↦ hball ?_ hwK
        rw [Metric.mem_ball, dist_comm, dist_eq_norm]
        exact h
      have hxz : ‖x - u n‖ < δ / 2 := by rwa [← dist_eq_norm]
      have htri := norm_sub_le_norm_sub_add_norm_sub x (u n) (v (u n))
      have hr : ‖x - u n‖ < ‖u n - v (u n)‖ := by linarith
      have hr0 : 0 < ‖u n - v (u n)‖ := lt_of_le_of_lt (norm_nonneg _) hr
      have e : ⟪u n - v (u n), x - v (u n)⟫ =
          ‖u n - v (u n)‖ ^ 2 + ⟪u n - v (u n), x - u n⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← inner_add_right]
        congr 1
        abel
      have cs := abs_le.mp (abs_real_inner_le_norm (u n - v (u n)) (x - u n))
      have hm := mul_lt_mul_of_pos_left hr hr0
      have key : 0 < ⟪u n - v (u n), x - v (u n)⟫ := by
        rw [e]
        nlinarith [cs.1]
      have hxn := (abs_le.mp (hx n)).2
      simp only [inner_sub_right] at key
      linarith

theorem gaussian_correlation_inequality {K L : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsClosed K) (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K)
    (hL : IsClosed L) (hLc : Convex ℝ L) (hLs : ∀ x ∈ L, -x ∈ L) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) K * stdGaussian (EuclideanSpace ℝ (Fin d)) L ≤
      stdGaussian (EuclideanSpace ℝ (Fin d)) (K ∩ L) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  rcases L.eq_empty_or_nonempty with rfl | hLne
  · simp
  obtain ⟨w, c, hc, rfl⟩ := exists_slabs hKne hK hKc hKs
  obtain ⟨w', c', hc', rfl⟩ := exists_slabs hLne hL hLc hLs
  set γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set KN : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun N ↦ {x | ∀ n : Fin N, |⟪w n, x⟫| ≤ c n}
  set LN : ℕ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun N ↦ {x | ∀ n : Fin N, |⟪w' n, x⟫| ≤ c' n}
  have hstep : ∀ N, γ (KN N) * γ (LN N) ≤ γ (KN N ∩ LN N) := fun N ↦
    stdGaussian_slabs (fun n : Fin N ↦ w n) (fun n ↦ w' n) (fun n ↦ c n) (fun n ↦ c' n)
      (fun n ↦ hc n) (fun n ↦ hc' n)
  have hanti : ∀ (u : ℕ → EuclideanSpace ℝ (Fin d)) (b : ℕ → ℝ),
      Antitone fun N ↦ {x : EuclideanSpace ℝ (Fin d) | ∀ n : Fin N, |⟪u n, x⟫| ≤ b n} := by
    intro u b M N hMN x hx n
    exact hx ⟨n, lt_of_lt_of_le n.2 hMN⟩
  have hinter : ∀ (u : ℕ → EuclideanSpace ℝ (Fin d)) (b : ℕ → ℝ),
      (⋂ N, {x : EuclideanSpace ℝ (Fin d) | ∀ n : Fin N, |⟪u n, x⟫| ≤ b n}) =
        {x | ∀ n, |⟪u n, x⟫| ≤ b n} := by
    intro u b
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h n ↦ h (n + 1) ⟨n, Nat.lt_succ_self n⟩, fun h N n ↦ h n⟩
  have hlim : ∀ (u : ℕ → EuclideanSpace ℝ (Fin d)) (b : ℕ → ℝ),
      Tendsto (fun N ↦ γ {x | ∀ n : Fin N, |⟪u n, x⟫| ≤ b n}) atTop
        (𝓝 (γ {x | ∀ n, |⟪u n, x⟫| ≤ b n})) := by
    intro u b
    have := tendsto_measure_iInter_atTop (μ := γ)
      (fun N ↦ (isClosed_slabs (fun n : Fin N ↦ u n) (fun n ↦ b n)).measurableSet
        |>.nullMeasurableSet) (hanti u b) ⟨0, measure_ne_top _ _⟩
    rw [hinter] at this
    exact this
  have hlimKL : Tendsto (fun N ↦ γ (KN N ∩ LN N)) atTop
      (𝓝 (γ ({x | ∀ n, |⟪w n, x⟫| ≤ c n} ∩ {x | ∀ n, |⟪w' n, x⟫| ≤ c' n}))) := by
    have := tendsto_measure_iInter_atTop (μ := γ) (s := fun N ↦ KN N ∩ LN N)
      (fun N ↦ ((isClosed_slabs (fun n : Fin N ↦ w n) (fun n ↦ c n)).inter
        (isClosed_slabs (fun n : Fin N ↦ w' n) (fun n ↦ c' n))).measurableSet
        |>.nullMeasurableSet)
      (fun M N hMN ↦ inter_subset_inter (hanti w c hMN) (hanti w' c' hMN))
      ⟨0, measure_ne_top _ _⟩
    have e : (⋂ n, KN n ∩ LN n) =
        {x | ∀ n, |⟪w n, x⟫| ≤ c n} ∩ {x | ∀ n, |⟪w' n, x⟫| ≤ c' n} := by
      rw [Set.iInter_inter_distrib]
      exact congrArg₂ (· ∩ ·) (hinter w c) (hinter w' c')
    rw [e] at this
    exact this
  have hprod := ENNReal.Tendsto.mul (hlim w c) (Or.inr (measure_ne_top _ _)) (hlim w' c')
    (Or.inr (measure_ne_top _ _))
  exact le_of_tendsto_of_tendsto' hprod hlimKL hstep

end B0142

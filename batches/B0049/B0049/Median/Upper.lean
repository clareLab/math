module

public import B0049.Median.Duality
public import B0049.Median.Gradient
public import B0049.Median.Merge
public import B0049.Cone.Main

@[expose] public section

namespace B0049

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace

theorem blockValue_of_two {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3)
    (h0 : 0 ≤ blockSum w β 0) (h1 : 0 ≤ blockSum w β 1) (h2 : blockSum w β 2 = 0) :
    blockValue w β = min (blockSum w β 0) (blockSum w β 1) := by
  rw [blockValue_def]
  rw [h2, max_eq_left h1, min_eq_right h1, min_eq_right h0]
  have e : blockSum w β 0 + blockSum w β 1 + 0 - max (blockSum w β 0) (blockSum w β 1) - 0 =
      min (blockSum w β 0) (blockSum w β 1) := by
    linarith [min_add_max (blockSum w β 0) (blockSum w β 1)]
  rw [e]
  exact orderedBlockValue_zero (min_le_max) (le_min h0 h1)

theorem blockValue_le_best {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3) :
    blockValue w β ≤ bestBlockValue w :=
  Finset.le_sup' (blockValue w) (Finset.mem_univ β)

theorem blockValue_nonneg {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (β : Fin k → Fin 3) :
    0 ≤ blockValue w β := by
  obtain ⟨σ, hv, -, -⟩ := blockValue_eq w β
  have hnn : ∀ j, 0 ≤ blockSum w β j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hw i
  rw [hv]
  exact orderedBlockValue_nonneg (hnn _) (hnn _) (hnn _)

theorem bestBlockValue_nonneg {k : ℕ} (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ bestBlockValue w :=
  (blockValue_nonneg w hw fun _ ↦ 0).trans (blockValue_le_best w _)

theorem le_blockValue_of_arcsin {k : ℕ} (w : Fin k → ℝ) (β : Fin k → Fin 3) {V : ℝ}
    (hV : 0 < V) (h0 : ∀ j, 0 ≤ blockSum w β j) (h1 : ∀ j, blockSum w β j < V)
    (h2 : π ≤ ∑ j, arcsin (blockSum w β j / V)) : V ≤ blockValue w β := by
  obtain ⟨σ, hv, hs01, hs12⟩ := blockValue_eq w β
  rw [hv]
  have hsum := sum_perm_three σ (fun j ↦ arcsin (blockSum w β j / V))
  rw [Fin.sum_univ_three] at h2
  have key := one_le_orderedBlockValue (a := blockSum w β (σ 2) / V)
    (b := blockSum w β (σ 1) / V) (c := blockSum w β (σ 0) / V)
    (div_le_div_of_nonneg_right hs12 hV.le) (div_le_div_of_nonneg_right hs01 hV.le)
    (div_nonneg (h0 _) hV.le) ((div_lt_one hV).2 (h1 _)) (by linarith)
  have e : ∀ j, blockSum w β j = V * (blockSum w β j / V) := fun j ↦ by field_simp
  rw [e (σ 2), e (σ 1), e (σ 0), orderedBlockValue_mul hV]
  nlinarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [DecidableEq E]

theorem sum_gaussianMass_normalCone {k : ℕ} [NeZero k] (x : Fin k → E) :
    ∑ y ∈ Finset.univ.image x, gaussianMass (normalCone x y) = 1 := by
  have h := integral_eq_sum_normalCone x (integrable_const (1 : ℝ) (μ := stdGaussian E))
  simpa [gaussianMass, measureReal_def] using h.symm

theorem medianValue_le_firstIntrinsicVolume {k : ℕ} [NeZero k] (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (x : Fin k → E) : medianValue w x ≤ bestBlockValue w * firstIntrinsicVolume x := by
  have hB0 := bestBlockValue_nonneg w hw
  set S := {y : Fin k → E | y 0 = 0 ∧ firstIntrinsicVolume y = 1} with hSdef
  have hScl : IsClosed S :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq continuous_firstIntrinsicVolume continuous_const)
  have hSb : S ⊆ Metric.closedBall 0 1 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    have := dist_le_firstIntrinsicVolume y i 0
    rw [hy.1, sub_zero, hy.2] at this
    exact this
  have hSc : IsCompact S := (isCompact_closedBall 0 1).of_isClosed_subset hScl hSb
  have hstar : ∀ V : ℝ, 0 ≤ V → (∀ y ∈ S, medianValue w y ≤ V) →
      ∀ y : Fin k → E, medianValue w y ≤ V * firstIntrinsicVolume y := by
    intro V hV hS y
    rcases (firstIntrinsicVolume_nonneg y).eq_or_lt with h0 | h0
    · have hy : ∀ i, y i = y 0 := fun i ↦ by
        have := dist_le_firstIntrinsicVolume y i 0
        rw [← h0] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      rw [← h0, mul_zero]
      refine (medianValue_le_sum hw y (y 0)).trans (le_of_eq ?_)
      simp [hy]
    · set c := firstIntrinsicVolume y
      have hmem : (fun i ↦ c⁻¹ • (y i + -y 0)) ∈ S := by
        refine ⟨by simp, ?_⟩
        rw [firstIntrinsicVolume_smul _ (inv_nonneg.2 h0.le), firstIntrinsicVolume_add_const,
          inv_mul_cancel₀ h0.ne']
      have h1 := hS _ hmem
      rw [medianValue_smul hw _ (inv_pos.2 h0), medianValue_add_const hw] at h1
      rw [inv_mul_le_iff₀ h0] at h1
      linarith
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · have h := hstar 0 le_rfl (by rw [hSe]; simp) x
    rw [zero_mul] at h
    exact h.trans (mul_nonneg hB0 (firstIntrinsicVolume_nonneg x))
  obtain ⟨xs, hxs, hmax⟩ := hSc.exists_isMaxOn hSne (continuous_medianValue hw).continuousOn
  obtain ⟨V, hVdef⟩ : ∃ V, medianValue w xs = V := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := by
    rw [← hVdef]
    exact medianValue_nonneg hw xs
  have hglob := hstar V hV0 fun y hy ↦ by
    rw [← hVdef]
    exact isMaxOn_iff.1 hmax y hy
  refine (hglob x).trans (mul_le_mul_of_nonneg_right ?_ (firstIntrinsicVolume_nonneg x))
  by_contra hcon
  push Not at hcon
  have hV : 0 < V := lt_of_le_of_lt hB0 hcon
  have hw1 : firstIntrinsicVolume xs = 1 := hxs.2
  set P := Finset.univ.image xs with hPdef
  set ω : E → ℝ := fun y ↦ ∑ i with xs i = y, w i with hωdef
  have hω0 : ∀ y ∈ P, 0 ≤ ω y := fun y _ ↦ Finset.sum_nonneg fun i _ ↦ hw i
  have hfilt : ∀ (q : E → Prop) [DecidablePred q],
      ∑ i with q (xs i), w i = ∑ y ∈ P with q y, ω y :=
    fun q _ ↦ (Finset.sum_congr (by ext i; simp [hPdef]) fun _ _ ↦ rfl).trans
      (sum_filter_mem_fiberSum Finset.univ w xs (P.filter q))
  have hlab : ∀ (q : E → Prop) [DecidablePred q], ∃ β : Fin k → Fin 3,
      blockSum w β 0 = ∑ y ∈ P with q y, ω y ∧ blockSum w β 1 = ∑ y ∈ P with ¬q y, ω y ∧
        blockSum w β 2 = 0 := by
    intro q _
    refine ⟨fun i ↦ if q (xs i) then 0 else 1, ?_, ?_, ?_⟩
    · rw [← hfilt]
      unfold blockSum
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h]
    · rw [← hfilt]
      unfold blockSum
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h]
    · unfold blockSum
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter] at hi
      split_ifs at hi with h <;> simp at hi
  have hsum0 : ∀ (q : E → Prop) [DecidablePred q], 0 ≤ ∑ y ∈ P with q y, ω y := fun q _ ↦
    Finset.sum_nonneg fun y hy ↦ hω0 y (Finset.mem_filter.1 hy).1
  have hmin2 : ∀ (q : E → Prop) [DecidablePred q],
      ∑ y ∈ P with q y, ω y < V ∨ ∑ y ∈ P with ¬q y, ω y < V := by
    intro q _
    obtain ⟨β, h0, h1, h2⟩ := hlab q
    have hv := blockValue_of_two w β (h0 ▸ hsum0 q) (h1 ▸ hsum0 (fun y ↦ ¬q y)) h2
    have hle := blockValue_le_best w β
    rw [hv, h0, h1] at hle
    rcases min_choice (∑ y ∈ P with q y, ω y) (∑ y ∈ P with ¬q y, ω y) with h | h
    · left
      rw [h] at hle
      linarith
    · right
      rw [h] at hle
      linarith
  have hlt : ∀ y ∈ P, ω y < V := by
    intro y hy
    by_contra hge
    push Not at hge
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨β, h0, h1, h2⟩ := hlab (fun z ↦ z = xs i0)
    have hv := blockValue_of_two w β (h0 ▸ hsum0 _) (h1 ▸ hsum0 (fun z ↦ ¬z = xs i0)) h2
    have hle := blockValue_le_best w β
    rw [hv, h0, h1] at hle
    have hA : ∑ z ∈ P with z = xs i0, ω z = ω (xs i0) := by
      rw [Finset.filter_eq' P (xs i0), ite_eq_left hy, Finset.sum_singleton]
    have hB : V ≤ ∑ z ∈ P with ¬z = xs i0, ω z := by
      rw [← hfilt (fun z ↦ ¬z = xs i0), ← hVdef]
      calc medianValue w xs ≤ ∑ i, w i * ‖xs i - xs i0‖ := medianValue_le_sum hw xs (xs i0)
        _ = ∑ i with ¬xs i = xs i0, w i * ‖xs i - xs i0‖ := by
            refine (Finset.sum_filter_of_ne fun i _ h ↦ ?_).symm
            intro heq
            rw [heq, sub_self, norm_zero, mul_zero] at h
            exact h rfl
        _ ≤ ∑ i with ¬xs i = xs i0, w i := Finset.sum_le_sum fun i _ ↦ by
            have := dist_le_firstIntrinsicVolume xs i i0
            rw [hw1] at this
            nlinarith [hw i, norm_nonneg (xs i - xs i0)]
    rw [hA] at hle
    have := le_min hge hB
    linarith
  obtain ⟨f, hf0, hfw, hfv⟩ := exists_dual_vectors hw xs
  rw [hVdef] at hfv
  have hwc : ∀ c : E, firstIntrinsicVolume (fun _ : Fin k ↦ c) = 0 := by
    intro c
    have h := firstIntrinsicVolume_add_const (fun _ : Fin k ↦ (0 : E)) c
    simp only [zero_add] at h
    rw [h]
    rw [firstIntrinsicVolume_def]
    simp only [supportFun_zero, integral_zero, mul_zero]
  have hP2 : ∀ y ∈ P, ∃ q ∈ P, q ≠ y := by
    intro y hy
    by_contra hcon2
    push Not at hcon2
    have hall : xs = fun _ ↦ y := by
      ext1 i
      exact hcon2 _ (Finset.mem_image_of_mem xs (Finset.mem_univ i))
    have := hwc y
    rw [← hall, hw1] at this
    exact one_ne_zero this
  have hb : ∀ y ∈ P, V * ‖scaledFirstMoment (normalCone xs y)‖ ≤ ω y := by
    intro y hy
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.1 hy
    set b := scaledFirstMoment (normalCone xs (xs i0)) with hbdef
    set F := ∑ i with xs i = xs i0, f i with hFdef
    have hd : ∀ u, V * ⟪u, b⟫ = ⟪F, u⟫ := by
      intro u
      have hF : ⟪F, u⟫ = ∑ i, if xs i = xs i0 then ⟪f i, u⟫ else 0 := by
        rw [hFdef, sum_inner, Finset.sum_filter]
      have hlin : (fun s ↦ ∑ i, ⟪f i, perturbPoint xs (xs i0) u s i⟫) =
          fun s ↦ ∑ i, ⟪f i, xs i⟫ + s * ⟪F, u⟫ := by
        ext s
        rw [hF, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h : xs i = xs i0 <;>
          simp [perturbPoint, h, inner_add_right, real_inner_smul_right]
      have h1 := (hasDerivAt_firstIntrinsicVolume_perturbPoint (x := xs) (p := xs i0) ⟨i0, rfl⟩
        u).const_mul V
      have h2 : HasDerivAt (fun s ↦ ∑ i, ⟪f i, perturbPoint xs (xs i0) u s i⟫) ⟪F, u⟫ 0 := by
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ⟪F, u⟫).const_add (∑ i, ⟪f i, xs i⟫)
      have hloc : IsLocalMin (fun s ↦ V * firstIntrinsicVolume (perturbPoint xs (xs i0) u s) -
          ∑ i, ⟪f i, perturbPoint xs (xs i0) u s i⟫) 0 := by
        refine Eventually.of_forall fun s ↦ ?_
        simp only [perturbPoint_zero, hw1, mul_one, hfv]
        have h3 := inner_sum_le_medianValue (w := w) (perturbPoint xs (xs i0) u s) hf0 hfw
        have h4 := hglob (perturbPoint xs (xs i0) u s)
        linarith
      have := hloc.hasDerivAt_eq_zero (h1.sub h2)
      linarith
    have hFn : ‖F‖ ≤ ω (xs i0) := by
      rw [hFdef]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hfw i)
    have h5 := hd b
    rw [real_inner_self_eq_norm_sq] at h5
    have h6 : ⟪F, b⟫ ≤ ω (xs i0) * ‖b‖ :=
      (real_inner_le_norm F b).trans (mul_le_mul_of_nonneg_right hFn (norm_nonneg b))
    rcases (norm_nonneg b).eq_or_lt with hb0 | hb0
    · rw [← hb0, mul_zero]
      exact hω0 _ hy
    · nlinarith
  have harc : ∀ y ∈ P, π * gaussianMass (normalCone xs y) ≤ arcsin (ω y / V) := by
    intro y hy
    obtain ⟨q, hq, hqy⟩ := hP2 y hy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hq
    have hA := scaledFirstMoment_bound_of_poly polyhedralBound (isClosed_normalCone xs y)
      (convex_normalCone xs y) (fun g hg t ht ↦ smul_mem_normalCone hg ht)
    have hp0 : 0 ≤ gaussianMass (normalCone xs y) := ENNReal.toReal_nonneg
    have hp1 : gaussianMass (normalCone xs y) ≤ 1 / 2 :=
      gaussianMass_le_half (sub_ne_zero.2 hqy.symm) fun g hg ↦ by
        show 0 ≤ ⟪y - xs l, g⟫
        rw [inner_sub_left]
        exact sub_nonneg.2 (hg l)
    have hm1 := norm_scaledFirstMoment_le_one (isClosed_normalCone xs y).measurableSet
    rw [sin_le_iff_arcsin hp0 hp1 (norm_nonneg _) hm1] at hA
    have hb' : ‖scaledFirstMoment (normalCone xs y)‖ ≤ ω y / V := by
      rw [le_div_iff₀ hV]
      linarith [hb y hy]
    exact hA.trans (arcsin_le_arcsin hb')
  have hii : π ≤ ∑ y ∈ P, arcsin (ω y / V) := by
    calc π = π * ∑ y ∈ P, gaussianMass (normalCone xs y) := by
          rw [hPdef, sum_gaussianMass_normalCone, mul_one]
      _ = ∑ y ∈ P, π * gaussianMass (normalCone xs y) := Finset.mul_sum _ _ _
      _ ≤ ∑ y ∈ P, arcsin (ω y / V) := Finset.sum_le_sum harc
  obtain ⟨γ, hγ1, hγ2⟩ := exists_three_block_partition P ω hω0 hV hlt hii fun T ↦ hmin2 (· ∈ T)
  have hβs : ∀ j, blockSum w (fun i ↦ γ (xs i)) j = ∑ y ∈ P with γ y = j, ω y :=
    fun j ↦ hfilt (fun y ↦ γ y = j)
  have h7 := le_blockValue_of_arcsin w (fun i ↦ γ (xs i)) hV
    (fun j ↦ by rw [hβs]; exact hsum0 _) (fun j ↦ by rw [hβs]; exact hγ1 j)
    (by simp_rw [hβs]; exact hγ2)
  have h8 := blockValue_le_best w (fun i ↦ γ (xs i))
  linarith

end B0049

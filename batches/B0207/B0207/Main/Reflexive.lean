module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology

theorem inclusionInDoubleDual_surjective_of_finiteDimensional (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ F) := by
  have e1 : Module.Dual ℝ F ≃ₗ[ℝ] StrongDual ℝ F := LinearMap.toContinuousLinearMap
  have : FiniteDimensional ℝ (StrongDual ℝ F) := e1.finiteDimensional
  have e2 : Module.Dual ℝ (StrongDual ℝ F) ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ F) :=
    LinearMap.toContinuousLinearMap
  have : FiniteDimensional ℝ (StrongDual ℝ (StrongDual ℝ F)) := e2.finiteDimensional
  have h1 : Module.finrank ℝ (StrongDual ℝ F) = Module.finrank ℝ F := by
    rw [← e1.finrank_eq, Subspace.dual_finrank_eq]
  have h2 : Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ F)) = Module.finrank ℝ F := by
    rw [← e2.finrank_eq, Subspace.dual_finrank_eq, h1]
  have hinj : Function.Injective (NormedSpace.inclusionInDoubleDual ℝ F).toLinearMap :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := F)).injective
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2.symm).mp hinj

theorem exists_norm_le_one_apply_eq_norm (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (φ : StrongDual ℝ F) : ∃ e : F, ‖e‖ ≤ 1 ∧ φ e = ‖φ‖ := by
  obtain ⟨Θ, hΘ, hΘφ⟩ := exists_dual_vector'' ℝ φ
  obtain ⟨e, rfl⟩ := inclusionInDoubleDual_surjective_of_finiteDimensional F Θ
  refine ⟨e, ?_, ?_⟩
  · have := (NormedSpace.inclusionInDoubleDualLi ℝ (E := F)).norm_map e
    change ‖NormedSpace.inclusionInDoubleDual ℝ F e‖ = ‖e‖ at this
    rw [← this]; exact hΘ
  · simpa using hΘφ

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]

theorem lp_two_toReal : (2 : ENNReal).toReal = 2 := by simp

theorem lp_two_sum_sq_le (y : lp E 2) (s : Finset ℕ) : ∑ k ∈ s, ‖y k‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have := lp.sum_rpow_le_norm_rpow (p := 2) (by simp) y s
  simpa [lp_two_toReal] using this

theorem lp_two_norm_sum_single_sq (f : ∀ k, E k) (s : Finset ℕ) :
    ‖∑ k ∈ s, lp.single 2 k (f k)‖ ^ 2 = ∑ k ∈ s, ‖f k‖ ^ 2 := by
  have := lp.norm_sum_single (p := 2) (by simp) f s
  simpa [lp_two_toReal] using this

variable [∀ k, NormedSpace ℝ (E k)]

theorem lp_two_separableSpace [∀ k, FiniteDimensional ℝ (E k)] :
    TopologicalSpace.SeparableSpace (lp E 2) := by
  let Φ : ∀ n : ℕ, (∀ k : Fin n, E k) → lp E 2 := fun n y => ∑ k : Fin n, lp.single 2 k (y k)
  have hΦ : ∀ n, Continuous (Φ n) := by
    intro n
    refine continuous_finsetSum _ fun k _ => ?_
    exact (lp.singleContinuousLinearMap ℝ E 2 k).continuous.comp (continuous_apply k)
  have hA : TopologicalSpace.IsSeparable (⋃ n, Set.range (Φ n)) :=
    TopologicalSpace.IsSeparable.iUnion fun n => TopologicalSpace.isSeparable_range (hΦ n)
  refine TopologicalSpace.isSeparable_univ_iff.mp (hA.closure.mono fun f _ => ?_)
  have hs := (lp.hasSum_single (p := 2) (by simp) f).tendsto_sum_nat
  refine mem_closure_of_tendsto hs (Eventually.of_forall fun n => ?_)
  refine Set.mem_iUnion.mpr ⟨n, fun k : Fin n => f k, ?_⟩
  simp only [Φ]
  exact (Finset.sum_range fun k => lp.single 2 k (f k)).symm

theorem lp_two_sum_sq_le_of_dual [∀ k, FiniteDimensional ℝ (E k)]
    (ψ : StrongDual ℝ (lp E 2)) (s : Finset ℕ) :
    ∑ k ∈ s, ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  set a : ℕ → ℝ := fun k => ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)‖
  choose e he1 he2 using fun k =>
    exists_norm_le_one_apply_eq_norm (E k) (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k))
  set A := ∑ k ∈ s, a k ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg _
  set Y : lp E 2 := ∑ k ∈ s, lp.single 2 k (a k • e k)
  have hY : ‖Y‖ ^ 2 ≤ A := by
    rw [lp_two_norm_sum_single_sq (fun k => a k • e k)]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]
    have : ‖e k‖ ^ 2 ≤ 1 := by
      have := he1 k
      nlinarith [norm_nonneg (e k)]
    nlinarith [sq_nonneg (a k)]
  have hψY : ψ Y = A := by
    simp only [Y, map_sum, A]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lp.single_smul, map_smul, smul_eq_mul]
    have := he2 k
    simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply] at this
    rw [this, sq]
  have hle : A ≤ ‖ψ‖ * ‖Y‖ := by
    rw [← hψY]; exact (le_abs_self _).trans (ψ.le_opNorm Y)
  have hYs : ‖Y‖ ≤ Real.sqrt A := Real.le_sqrt_of_sq_le hY
  have hsq : A ≤ ‖ψ‖ * Real.sqrt A :=
    hle.trans (mul_le_mul_of_nonneg_left hYs (norm_nonneg _))
  rcases hA.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hpos
    have : Real.sqrt A ≤ ‖ψ‖ := by
      have h := Real.mul_self_sqrt hA
      nlinarith
    calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA).symm
      _ ≤ ‖ψ‖ ^ 2 := by gcongr

theorem lp_two_dual_hasSum [∀ k, FiniteDimensional ℝ (E k)] (ψ : StrongDual ℝ (lp E 2)) :
    HasSum (fun k => (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)).comp
      (lp.evalCLM ℝ E 2 k)) ψ := by
  set a : ℕ → ℝ := fun k => ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)‖
  have hsum : Summable fun k => a k ^ 2 :=
    summable_of_sum_le (fun k => sq_nonneg _) (lp_two_sum_sq_le_of_dual ψ)
  set T := ∑' k, a k ^ 2
  have hfin : ∀ s t : Finset ℕ, Disjoint s t → ∑ k ∈ t, a k ^ 2 ≤ T - ∑ k ∈ s, a k ^ 2 := by
    intro s t hst
    have := hsum.sum_le_tsum (s ∪ t) (fun k _ => sq_nonneg (a k))
    rw [Finset.sum_union hst] at this
    linarith
  have hbound : ∀ s : Finset ℕ, ∀ y : lp E 2,
      |(ψ - ∑ k ∈ s, (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)).comp
        (lp.evalCLM ℝ E 2 k)) y| ≤ Real.sqrt (T - ∑ k ∈ s, a k ^ 2) * ‖y‖ := by
    intro s y
    set z : lp E 2 := y - ∑ k ∈ s, lp.single 2 k (y k)
    have hz : ∀ k, z k = if k ∈ s then 0 else y k := by
      intro k
      simp only [z, lp.coeFn_sub, lp.coeFn_sum, Pi.sub_apply, Finset.sum_apply,
        lp.coeFn_single]
      split_ifs with h
      · rw [Finset.sum_eq_single_of_mem k h]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
      · rw [Finset.sum_eq_zero]
        · simp
        · intro j hj; have : k ≠ j := fun e => h (e ▸ hj)
          simp [this]
    have hval : (ψ - ∑ k ∈ s, (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)).comp
        (lp.evalCLM ℝ E 2 k)) y = ψ z := by
      simp only [z, map_sub, map_sum, sub_apply,
        FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
        lp.singleContinuousLinearMap_apply]
      rfl
    rw [hval]
    have hz2 := (lp.hasSum_single (p := 2) (by simp) z).mapL ψ
    refine le_of_tendsto' (hz2.tendsto_sum_nat.abs) fun n => ?_
    set t := Finset.range n \ s
    have hsplit : ∑ k ∈ Finset.range n, ψ (lp.single 2 k (z k)) =
        ∑ k ∈ t, ψ (lp.single 2 k (y k)) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := Finset.range n) (s₂ := s))]
      have h0 : ∑ k ∈ Finset.range n ∩ s, ψ (lp.single 2 k (z k)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        simp [hz k, (Finset.mem_inter.mp hk).2]
      rw [h0, add_zero]
      have hsd : Finset.range n \ (Finset.range n ∩ s) = t := by
        ext k; simp [t]
      rw [hsd]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp [hz k, (Finset.mem_sdiff.mp hk).2]
    rw [hsplit]
    have hterm : ∀ k, |ψ (lp.single 2 k (y k))| ≤ a k * ‖y k‖ := by
      intro k
      have := (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)).le_opNorm (y k)
      simpa using this
    have hdisj : Disjoint s t := by
      rw [Finset.disjoint_left]; intro k hk hkt; exact (Finset.mem_sdiff.mp hkt).2 hk
    calc |∑ k ∈ t, ψ (lp.single 2 k (y k))| ≤ ∑ k ∈ t, a k * ‖y k‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
      _ ≤ Real.sqrt (∑ k ∈ t, a k ^ 2) * Real.sqrt (∑ k ∈ t, ‖y k‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ Real.sqrt (T - ∑ k ∈ s, a k ^ 2) * ‖y‖ := by
          gcongr
          · exact hfin s t hdisj
          · rw [Real.sqrt_le_left (norm_nonneg _)]; exact lp_two_sum_sq_le y t
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have htail : Tendsto (fun s : Finset ℕ => Real.sqrt (T - ∑ k ∈ s, a k ^ 2)) atTop (𝓝 0) := by
    have h : HasSum (fun k => a k ^ 2) T := hsum.hasSum
    have : Tendsto (fun s : Finset ℕ => T - ∑ k ∈ s, a k ^ 2) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := T)).sub h
      rwa [sub_self] at this
    simpa using this.sqrt
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) htail
  rw [norm_sub_rev]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
  rw [Real.norm_eq_abs]
  exact hbound s y

theorem lp_two_inclusionInDoubleDual_surjective [∀ k, FiniteDimensional ℝ (E k)] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp E 2)) := by
  intro Φ
  let π : ∀ k, lp E 2 →L[ℝ] E k := fun k => lp.evalCLM ℝ E 2 k
  let pre : ∀ k, StrongDual ℝ (E k) →L[ℝ] StrongDual ℝ (lp E 2) :=
    fun k => (ContinuousLinearMap.compL ℝ (lp E 2) (E k) ℝ).flip (π k)
  have hpre : ∀ k φ, pre k φ = φ.comp (π k) := fun k φ => rfl
  choose x hx using fun k =>
    inclusionInDoubleDual_surjective_of_finiteDimensional (E k) (Φ.comp (pre k))
  have hxφ : ∀ k (φ : StrongDual ℝ (E k)), φ (x k) = Φ (φ.comp (π k)) := by
    intro k φ
    have := congrArg (fun Θ => Θ φ) (hx k)
    simpa [hpre] using this
  have hsum : ∀ s : Finset ℕ, ∑ k ∈ s, ‖x k‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
    intro s
    choose φ hφ1 hφ2 using fun k => exists_dual_vector'' ℝ (x k)
    set A := ∑ k ∈ s, ‖x k‖ ^ 2
    have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => sq_nonneg _
    set ψ : StrongDual ℝ (lp E 2) := ∑ k ∈ s, ‖x k‖ • (φ k).comp (π k)
    have hψ : ‖ψ‖ ≤ Real.sqrt A := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
      have hterm : ∀ k, |‖x k‖ * φ k (y k)| ≤ ‖x k‖ * ‖y k‖ := by
        intro k
        rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
        gcongr
        have := (φ k).le_opNorm (y k)
        rw [Real.norm_eq_abs] at this
        exact this.trans (by nlinarith [hφ1 k, norm_nonneg (y k)])
      have hψy : ψ y = ∑ k ∈ s, ‖x k‖ * φ k (y k) := by
        simp [ψ, π, lp.evalCLM]
      rw [Real.norm_eq_abs, hψy]
      calc |∑ k ∈ s, ‖x k‖ * φ k (y k)| ≤ ∑ k ∈ s, ‖x k‖ * ‖y k‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => hterm k)
        _ ≤ Real.sqrt A * Real.sqrt (∑ k ∈ s, ‖y k‖ ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ Real.sqrt A * ‖y‖ := by
            gcongr
            rw [Real.sqrt_le_left (norm_nonneg _)]; exact lp_two_sum_sq_le y s
    have hΦψ : Φ ψ = A := by
      simp only [ψ, map_sum, map_smul, smul_eq_mul, A]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hxφ, hφ2, sq]
      simp
    have hle : A ≤ ‖Φ‖ * Real.sqrt A := by
      have h := (le_abs_self (Φ ψ)).trans ((Φ.le_opNorm ψ).trans
        (mul_le_mul_of_nonneg_left hψ (norm_nonneg _)))
      rwa [hΦψ] at h
    rcases hA.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hpos
      have : Real.sqrt A ≤ ‖Φ‖ := by
        have h := Real.mul_self_sqrt hA
        nlinarith
      calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA).symm
        _ ≤ ‖Φ‖ ^ 2 := by gcongr
  have hmem : Memℓp x 2 := by
    refine memℓp_gen' (C := ‖Φ‖ ^ 2) fun s => ?_
    simpa [lp_two_toReal] using hsum s
  refine ⟨⟨x, hmem⟩, ?_⟩
  ext ψ
  have h1 := (lp.hasSum_single (p := 2) (by simp) (⟨x, hmem⟩ : lp E 2)).mapL ψ
  have h2 := (lp_two_dual_hasSum ψ).mapL Φ
  have heq : ∀ k, ψ (lp.single 2 k (x k)) =
      Φ ((ψ.comp (lp.singleContinuousLinearMap ℝ E 2 k)).comp (lp.evalCLM ℝ E 2 k)) := by
    intro k
    rw [← hxφ]
    rfl
  rw [NormedSpace.dual_def]
  refine h1.unique ?_
  convert h2 using 1
  funext k
  exact heq k

end

end B0207

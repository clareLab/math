module

public import B0206.Banach.EllTwo
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace B0206.Banach

open Finset Filter Topology

noncomputable section

theorem finrank_strongDual (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] : Module.finrank ℝ (StrongDual ℝ Y) = Module.finrank ℝ Y := by
  rw [← (LinearMap.toContinuousLinearMap : Module.Dual ℝ Y ≃ₗ[ℝ] StrongDual ℝ Y).finrank_eq,
    Subspace.dual_finrank_eq]

theorem surjective_inclusionInDoubleDual (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  have hinj : Function.Injective (NormedSpace.inclusionInDoubleDual ℝ X) :=
    (NormedSpace.inclusionInDoubleDualLi (E := X) ℝ).injective
  have hrank : Module.finrank ℝ X = Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ X)) := by
    rw [finrank_strongDual, finrank_strongDual]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap)).1 hinj

section EllTwo

variable {J : Type*} {E : J → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]

theorem separableSpace_lp [Countable J] [DecidableEq J] [∀ j, FiniteDimensional ℝ (E j)] :
    TopologicalSpace.SeparableSpace (lp E 2) := by
  have hsep : TopologicalSpace.IsSeparable (⋃ j, Set.range (lp.single (E := E) 2 j)) :=
    TopologicalSpace.IsSeparable.iUnion fun j =>
      TopologicalSpace.isSeparable_range (lp.singleContinuousLinearMap ℝ E 2 j).continuous
  have hcl := (hsep.span (R := ℝ)).closure
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine hcl.mono fun f _ => ?_
  have hf : Tendsto (fun s : Finset J => ∑ j ∈ s, lp.single 2 j (f j)) atTop (𝓝 f) :=
    lp.hasSum_single (by norm_num) f
  exact mem_closure_of_tendsto hf (Eventually.of_forall fun s => Submodule.sum_mem _ fun j _ =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨j, Set.mem_range_self _⟩))

omit [∀ j, NormedSpace ℝ (E j)] in
theorem lp_sum_single_apply [DecidableEq J] (t : Finset J) (v : ∀ j, E j) (i : J) :
    (∑ j ∈ t, lp.single 2 j (v j) : lp E 2) i = if i ∈ t then v i else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  exact Finset.sum_pi_single i v t

theorem sum_sq_le_of_le_mul_sqrt {S M : ℝ} (hS : 0 ≤ S) (hM : 0 ≤ M)
    (h : S ≤ M * Real.sqrt S) : S ≤ M ^ 2 := by
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have hsq : Real.sqrt S ≤ M := by
    have h1 := Real.sqrt_pos.2 h0
    have h2 := Real.sq_sqrt hS
    nlinarith
  calc S = Real.sqrt S ^ 2 := (Real.sq_sqrt hS).symm
    _ ≤ M ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2

theorem sum_norm_comp_single_sq_le [DecidableEq J] [∀ j, FiniteDimensional ℝ (E j)]
    (ψ : StrongDual ℝ (lp E 2)) (t : Finset J) :
    ∑ j ∈ t, ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  classical
  choose e he1 he using fun j => exists_norm_eq_apply
    (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j))
  set c : J → ℝ := fun j => ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)‖ with hc
  let f : lp E 2 := ∑ j ∈ t, lp.single 2 j (c j • e j)
  have hf : ψ f = ∑ j ∈ t, c j ^ 2 := by
    simp only [f, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)) (c j • e j) = c j ^ 2
    rw [map_smul, he j, smul_eq_mul, sq]
  have hnf : ‖f‖ ^ 2 ≤ ∑ j ∈ t, c j ^ 2 := by
    rw [lp_norm_sq]
    have hfi : ∀ i, ‖f i‖ ^ 2 = if i ∈ t then ‖c i • e i‖ ^ 2 else 0 := fun i => by
      simp only [f]
      rw [lp_sum_single_apply t (fun j => c j • e j) i]
      split_ifs <;> simp
    rw [tsum_eq_sum (s := t) fun i hi => by rw [hfi, ite_eq_right hi]]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [hfi, ite_eq_left hi, norm_smul, mul_pow, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (he1 i))
  have hS0 : 0 ≤ ∑ j ∈ t, c j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine sum_sq_le_of_le_mul_sqrt hS0 (norm_nonneg ψ) ?_
  calc ∑ j ∈ t, c j ^ 2 = ψ f := hf.symm
    _ ≤ ‖ψ f‖ := le_abs_self _
    _ ≤ ‖ψ‖ * ‖f‖ := ψ.le_opNorm f
    _ ≤ ‖ψ‖ * Real.sqrt (∑ j ∈ t, c j ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [← Real.sqrt_sq (norm_nonneg f)]
        exact Real.sqrt_le_sqrt hnf

theorem tendsto_dual_approx [DecidableEq J] [∀ j, FiniteDimensional ℝ (E j)]
    (ψ : StrongDual ℝ (lp E 2)) :
    Tendsto (fun s : Finset J => ∑ j ∈ s,
      (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)).comp (lp.evalCLM ℝ E 2 j)) atTop (𝓝 ψ) := by
  set G : J → ℝ := fun j => ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)‖ ^ 2 with hG
  have hG0 : ∀ j, 0 ≤ G j := fun j => sq_nonneg _
  have hGs : Summable G := summable_of_sum_le hG0 (sum_norm_comp_single_sq_le ψ)
  have htail : Tendsto (fun s : Finset J => ∑' j, G j - ∑ j ∈ s, G j) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : Finset J => ∑ j ∈ s, G j) atTop (𝓝 (∑' j, G j)) := hGs.hasSum
    simpa using (tendsto_const_nhds (x := ∑' j, G j)).sub h1
  have hbound : ∀ s : Finset J, ‖ψ - ∑ j ∈ s,
      (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)).comp (lp.evalCLM ℝ E 2 j)‖ ≤
        Real.sqrt (∑' j, G j - ∑ j ∈ s, G j) := by
    intro s
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
    have hf : Tendsto (fun t : Finset J => ∑ j ∈ t, ψ (lp.single 2 j (f j))) atTop
        (𝓝 (ψ f)) := (lp.hasSum_single (by norm_num) f).map ψ ψ.continuous
    have hval : (ψ - ∑ j ∈ s, (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)).comp
        (lp.evalCLM ℝ E 2 j)) f = ψ f - ∑ j ∈ s, ψ (lp.single 2 j (f j)) := by
      rw [sub_apply, sum_apply]
      rfl
    rw [hval]
    have hb : ∀ t : Finset J, s ⊆ t → ‖∑ j ∈ t, ψ (lp.single 2 j (f j)) -
        ∑ j ∈ s, ψ (lp.single 2 j (f j))‖ ≤ Real.sqrt (∑' j, G j - ∑ j ∈ s, G j) * ‖f‖ := by
      intro t hst
      rw [← Finset.sum_sdiff hst, add_sub_cancel_right]
      have htl : ∑ j ∈ t \ s, G j ≤ ∑' j, G j - ∑ j ∈ s, G j := by
        have h1 := hGs.sum_le_tsum t fun j _ => hG0 j
        rw [← Finset.sum_sdiff hst] at h1
        linarith
      calc ‖∑ j ∈ t \ s, ψ (lp.single 2 j (f j))‖
          ≤ ∑ j ∈ t \ s, ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)‖ * ‖f j‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
              (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)).le_opNorm (f j))
        _ ≤ Real.sqrt (∑ j ∈ t \ s, ‖ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)‖ ^ 2) *
              Real.sqrt (∑ j ∈ t \ s, ‖f j‖ ^ 2) := sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ Real.sqrt (∑' j, G j - ∑ j ∈ s, G j) * ‖f‖ := by
            refine mul_le_mul (Real.sqrt_le_sqrt htl) ?_ (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
            rw [← Real.sqrt_sq (norm_nonneg f)]
            exact Real.sqrt_le_sqrt (lp_sum_sq_le f _)
    have hlim : Tendsto (fun t : Finset J => ‖∑ j ∈ t, ψ (lp.single 2 j (f j)) -
        ∑ j ∈ s, ψ (lp.single 2 j (f j))‖) atTop
        (𝓝 ‖ψ f - ∑ j ∈ s, ψ (lp.single 2 j (f j))‖) := (hf.sub_const _).norm
    exact le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨s, fun t ht => hb t ht⟩)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s => norm_nonneg _) (fun s => ?_) (by simpa using htail.sqrt)
  rw [norm_sub_rev]
  exact hbound s

theorem isReflexive_lp [DecidableEq J] [∀ j, FiniteDimensional ℝ (E j)] :
    IsReflexive (lp E 2) := by
  classical
  intro Λ
  have hx : ∀ j, ∃ v : E j, ∀ φ : StrongDual ℝ (E j),
      φ v = Λ (φ.comp (lp.evalCLM ℝ E 2 j)) := fun j => by
    let Λj : StrongDual ℝ (StrongDual ℝ (E j)) := LinearMap.toContinuousLinearMap
      { toFun := fun φ => Λ (φ.comp (lp.evalCLM ℝ E 2 j))
        map_add' := fun φ ψ => by rw [ContinuousLinearMap.add_comp, map_add]
        map_smul' := fun c φ => by
          rw [ContinuousLinearMap.smul_comp, map_smul]
          rfl }
    obtain ⟨v, hv⟩ := surjective_inclusionInDoubleDual (E j) Λj
    exact ⟨v, fun φ => by rw [← NormedSpace.dual_def, hv]; rfl⟩
  choose x hxΛ using hx
  have hbound : ∀ s : Finset J, ∑ j ∈ s, ‖x j‖ ^ 2 ≤ ‖Λ‖ ^ 2 := by
    intro s
    choose φ hφ1 hφx using fun j => exists_dual_vector'' ℝ (x j)
    let ψ : StrongDual ℝ (lp E 2) := ∑ j ∈ s, ‖x j‖ • (φ j).comp (lp.evalCLM ℝ E 2 j)
    have hψΛ : Λ ψ = ∑ j ∈ s, ‖x j‖ ^ 2 := by
      simp only [ψ, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hxΛ, hφx j]
      simp [sq]
    have hS0 : 0 ≤ ∑ j ∈ s, ‖x j‖ ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hψ : ‖ψ‖ ≤ Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
      have e : ψ f = ∑ j ∈ s, ‖x j‖ * φ j (f j) := by
        simp only [ψ, sum_apply, smul_apply,
          smul_eq_mul]
        rfl
      rw [e, Real.norm_eq_abs]
      calc |∑ j ∈ s, ‖x j‖ * φ j (f j)| ≤ ∑ j ∈ s, ‖x j‖ * ‖f j‖ := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc |φ j (f j)| = ‖φ j (f j)‖ := rfl
              _ ≤ ‖φ j‖ * ‖f j‖ := (φ j).le_opNorm (f j)
              _ ≤ 1 * ‖f j‖ := mul_le_mul_of_nonneg_right (hφ1 j) (norm_nonneg _)
              _ = ‖f j‖ := one_mul _
        _ ≤ Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * Real.sqrt (∑ j ∈ s, ‖f j‖ ^ 2) :=
            sum_mul_le_sqrt_mul_sqrt _ _ _
        _ ≤ Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) * ‖f‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            rw [← Real.sqrt_sq (norm_nonneg f)]
            exact Real.sqrt_le_sqrt (lp_sum_sq_le f s)
    refine sum_sq_le_of_le_mul_sqrt hS0 (norm_nonneg Λ) ?_
    calc ∑ j ∈ s, ‖x j‖ ^ 2 = Λ ψ := hψΛ.symm
      _ ≤ ‖Λ ψ‖ := le_abs_self _
      _ ≤ ‖Λ‖ * ‖ψ‖ := Λ.le_opNorm ψ
      _ ≤ ‖Λ‖ * Real.sqrt (∑ j ∈ s, ‖x j‖ ^ 2) := mul_le_mul_of_nonneg_left hψ (norm_nonneg Λ)
  have hmem : Memℓp x 2 := by
    apply memℓp_gen
    rw [show (2 : ENNReal).toReal = 2 by norm_num]
    simpa only [Real.rpow_two] using summable_of_sum_le (fun j => sq_nonneg _) hbound
  refine ⟨⟨x, hmem⟩, ?_⟩
  ext ψ
  rw [NormedSpace.dual_def]
  have hΛ : Tendsto (fun s : Finset J => Λ (∑ j ∈ s,
      (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)).comp (lp.evalCLM ℝ E 2 j))) atTop
      (𝓝 (Λ ψ)) := (Λ.continuous.tendsto ψ).comp (tendsto_dual_approx ψ)
  have hψx : Tendsto (fun s : Finset J => Λ (∑ j ∈ s,
      (ψ.comp (lp.singleContinuousLinearMap ℝ E 2 j)).comp (lp.evalCLM ℝ E 2 j))) atTop
      (𝓝 (ψ ⟨x, hmem⟩)) := by
    have hsum : Tendsto (fun s : Finset J => ∑ j ∈ s, ψ (lp.single 2 j (x j))) atTop
        (𝓝 (ψ ⟨x, hmem⟩)) := (lp.hasSum_single (by norm_num) ⟨x, hmem⟩).map ψ ψ.continuous
    refine hsum.congr fun s => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hxΛ]
    rfl
  exact tendsto_nhds_unique hψx hΛ

end EllTwo

theorem ellTwoSum : ∀ (J : Type) [DecidableEq J] (E : J → Type) [∀ j, NormedAddCommGroup (E j)]
    [∀ j, NormedSpace ℝ (E j)],
    (∀ (N : ℕ) (K : ℝ), (∀ j, OrthoBound (E j) N K) → OrthoBound (lp E 2) N K) ∧
    (∀ a T : ℝ, 1 ≤ a → a ≤ 2 → (∀ j, TypeConst (E j) a T) → TypeConst (lp E 2) a T) ∧
    (∀ b C : ℝ, 2 ≤ b → (∀ j, CotypeConst (E j) b C) → CotypeConst (lp E 2) b C) ∧
    (∀ j (x y : E j), ‖lp.single 2 j x - lp.single 2 j y‖ = ‖x - y‖) ∧
    (Countable J → (∀ j, FiniteDimensional ℝ (E j)) →
      TopologicalSpace.SeparableSpace (lp E 2) ∧ IsReflexive (lp E 2)) :=
  fun _ _ _ _ _ => ⟨fun _ _ h => orthoBound_lp h, fun _ _ ha1 ha2 h => typeConst_lp ha1 ha2 h,
    fun _ _ hb h => cotypeConst_lp hb h, fun j x y => norm_single_sub j x y,
    fun hJ hE => by
      have := hJ
      have := hE
      exact ⟨separableSpace_lp, isReflexive_lp⟩⟩

end

end B0206.Banach

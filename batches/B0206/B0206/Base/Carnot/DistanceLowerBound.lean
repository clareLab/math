module

public import B0206.Base.Carnot.DistanceContinuity
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace B0206.Base

namespace Stratification

open Filter Topology Finset Metric

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (σ : Stratification 𝔤)

noncomputable def layerProjection (j : Fin σ.step) : 𝔤 →ₗ[ℝ] 𝔤 :=
  (σ.layerFamily j).subtype ∘ₗ DirectSum.component ℝ (Fin σ.step) (fun i => σ.layerFamily i) j ∘ₗ
    σ.decomposition.toLinearMap

noncomputable def layerTruncation (n : ℕ) (x : 𝔤) : 𝔤 :=
  ∑ i ∈ univ.filter (fun i : Fin σ.step => (i : ℕ) < n), σ.layerProjection i x

theorem layerProjection_mem (j : Fin σ.step) (x : 𝔤) :
    σ.layerProjection j x ∈ σ.layer ((j : ℕ) + 1) :=
  Submodule.coe_mem _

theorem layerProjection_of_mem {i j : Fin σ.step} {x : 𝔤} (hx : x ∈ σ.layer ((i : ℕ) + 1)) :
    σ.layerProjection j x = if i = j then x else 0 := by
  simp only [layerProjection, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    σ.decomposition_of_mem hx, ← DirectSum.lof_eq_of ℝ, DirectSum.component.of]
  split_ifs with h
  · subst h; rfl
  · simp

theorem sum_layerProjection (x : 𝔤) : ∑ j, σ.layerProjection j x = x := by
  refine Submodule.iSup_induction (motive := fun x => ∑ j, σ.layerProjection j x = x) _
    (σ.mem_iSup_layer x) (fun i a ha => ?_) (by simp) (fun a b ha hb => ?_)
  · simp only [σ.layerProjection_of_mem ha, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [map_add, Finset.sum_add_distrib, ha, hb]

theorem layerProjection_eq_zero_of_mem {j : Fin σ.step} {k : ℕ} (hk : (j : ℕ) + 2 ≤ k) {x : 𝔤}
    (hx : x ∈ σ.lowerCentralPiece k) : σ.layerProjection j x = 0 := by
  refine Submodule.iSup_induction (motive := fun x => σ.layerProjection j x = 0) _ hx
    (fun m a ha => ?_) (map_zero _) (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
  by_cases hs : k + m ≤ σ.step
  · rw [σ.gradedPiece_of ⟨by omega, hs⟩] at ha
    have ha' : a ∈ σ.layer (((⟨k + m - 1, by omega⟩ : Fin σ.step) : ℕ) + 1) := by
      simpa [show k + m - 1 + 1 = k + m by omega] using ha
    rw [σ.layerProjection_of_mem ha', ite_eq_right]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  · rw [σ.eq_zero_of_mem_gradedPiece (by omega) ha, map_zero]

theorem sub_layerTruncation_mem (n : ℕ) (x : 𝔤) :
    x - σ.layerTruncation n x ∈ σ.lowerCentralPiece (n + 1) := by
  have hsum := σ.sum_layerProjection x
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin σ.step => (j : ℕ) < n)] at hsum
  have e : x - σ.layerTruncation n x =
      ∑ j ∈ univ.filter (fun j : Fin σ.step => ¬ (j : ℕ) < n), σ.layerProjection j x := by
    rw [layerTruncation, sub_eq_iff_eq_add', hsum]
  rw [e]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [Finset.mem_filter] at hj
  exact σ.gradedPiece_le_lowerCentralPiece (by omega)
    (σ.layer_le_gradedPiece j (σ.layerProjection_mem j x))

theorem layerProjection_dilation (r : ℝ) (j : Fin σ.step) (x : 𝔤) :
    σ.layerProjection j (σ.dilation r x) = r ^ ((j : ℕ) + 1) • σ.layerProjection j x := by
  refine Submodule.iSup_induction (motive := fun x => σ.layerProjection j (σ.dilation r x) =
    r ^ ((j : ℕ) + 1) • σ.layerProjection j x) _ (σ.mem_iSup_layer x) (fun i a ha => ?_)
    (by simp) (fun a b ha hb => by rw [map_add, map_add, ha, hb, map_add, smul_add])
  rw [σ.dilation_of_mem r ha, map_smul, σ.layerProjection_of_mem ha]
  split_ifs with h
  · subst h; rfl
  · rw [smul_zero, smul_zero]

variable [FiniteDimensional ℝ 𝔤]

theorem exists_norm_coordinateEquiv_layerProjection_le (j : Fin σ.step) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ x : 𝔤,
      ‖coordinateEquiv 𝔤 (σ.layerProjection j x)‖ ≤ P * ‖coordinateEquiv 𝔤 x‖ := by
  obtain ⟨L, hL⟩ : ∃ L : CoordinateSpace 𝔤 →L[ℝ] CoordinateSpace 𝔤, ∀ x,
      L x = coordinateEquiv 𝔤 (σ.layerProjection j ((coordinateEquiv 𝔤).symm x)) :=
    ⟨LinearMap.toContinuousLinearMap ((coordinateEquiv 𝔤).toLinearMap ∘ₗ
      σ.layerProjection j ∘ₗ (coordinateEquiv 𝔤).symm.toLinearMap), fun x => rfl⟩
  refine ⟨‖L‖, norm_nonneg _, fun x => ?_⟩
  have h := L.le_opNorm (coordinateEquiv 𝔤 x)
  rwa [hL, LinearEquiv.symm_apply_apply] at h

theorem exists_norm_coordinateEquiv_layer_one_le :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ w : σ.layer 1,
      ‖coordinateEquiv 𝔤 (w : 𝔤)‖ ≤ Q * Real.sqrt (σ.inner w w) := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin σ.horizontalRank) →L[ℝ] CoordinateSpace 𝔤,
      ∀ a, L a = coordinateEquiv 𝔤 (σ.horizontalEquiv a : 𝔤) :=
    ⟨LinearMap.toContinuousLinearMap ((coordinateEquiv 𝔤).toLinearMap ∘ₗ
      (σ.layer 1).subtype ∘ₗ σ.horizontalEquiv.toLinearMap), fun a => rfl⟩
  refine ⟨‖L‖, norm_nonneg _, fun w => ?_⟩
  have h := L.le_opNorm (σ.horizontalEquiv.symm w)
  rw [hL, LinearEquiv.apply_symm_apply] at h
  have hs := σ.sqrt_inner_horizontalEquiv (σ.horizontalEquiv.symm w)
  rw [LinearEquiv.apply_symm_apply] at hs
  rw [hs]
  exact h

variable (h2 : 2 ≤ σ.step)
include h2

theorem exists_norm_coordinateMul_sub_le (R c : ℝ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ z w : CoordinateSpace 𝔤, ‖z‖ ≤ R → ‖w‖ ≤ c → ‖σ.coordinateMul z w - z‖ ≤ M * ‖w‖ := by
  have hF : ContDiff ℝ 1 (fun p : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 =>
      σ.coordinateMul p.1 p.2 - p.1) := by
    have h := (σ.contDiff_coordinateMul (n := 1)).sub
      (contDiff_fst : ContDiff ℝ 1 (Prod.fst : CoordinateSpace 𝔤 × CoordinateSpace 𝔤 →
        CoordinateSpace 𝔤))
    exact h
  have hs : IsCompact (closedBall (0 : CoordinateSpace 𝔤) R ×ˢ
      closedBall (0 : CoordinateSpace 𝔤) c) :=
    (isCompact_closedBall 0 R).prod (isCompact_closedBall 0 c)
  obtain ⟨M, hM⟩ :=
    hs.exists_bound_of_continuousOn (hF.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z w hz hw => ?_⟩
  have hconv : Convex ℝ (closedBall (0 : CoordinateSpace 𝔤) R ×ˢ
      closedBall (0 : CoordinateSpace 𝔤) c) :=
    (convex_closedBall 0 R).prod (convex_closedBall 0 c)
  have hz0 : ((z, 0) : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) ∈
      closedBall (0 : CoordinateSpace 𝔤) R ×ˢ closedBall (0 : CoordinateSpace 𝔤) c :=
    ⟨by simpa using hz, by simpa using (norm_nonneg w).trans hw⟩
  have hzw : ((z, w) : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) ∈
      closedBall (0 : CoordinateSpace 𝔤) R ×ˢ closedBall (0 : CoordinateSpace 𝔤) c :=
    ⟨by simpa using hz, by simpa using hw⟩
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ => (hF.differentiable (by norm_num)) p) (fun p hp => (hM p hp).trans (le_max_left M 0))
    hz0 hzw
  have hnorm : ‖((z, w) : CoordinateSpace 𝔤 × CoordinateSpace 𝔤) - (z, 0)‖ = ‖w‖ := by
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_def]
    simp
  rw [hnorm] at h
  simp only [σ.coordinateMul_zero_right h2, sub_self, sub_zero] at h
  exact h

omit h2 in
theorem coordinateEquiv_bchProduct (a b : 𝔤) :
    coordinateEquiv 𝔤 (bchProduct σ.step a b) =
      σ.coordinateMul (coordinateEquiv 𝔤 a) (coordinateEquiv 𝔤 b) := by
  rw [coordinateMul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem exists_norm_layerProjection_groupProduct_le (n : ℕ) :
    ∃ C : Fin σ.step → ℝ, ∀ j : Fin σ.step, (j : ℕ) < n →
      ∀ v : List (σ.layer 1), σ.polygonLength v ≤ 1 →
        ‖coordinateEquiv 𝔤 (σ.layerProjection j (σ.groupProduct (v.map Subtype.val)))‖ ≤ C j := by
  induction n with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    by_cases hn : n < σ.step
    swap
    · exact ⟨C, fun j hj => hC j (by omega)⟩
    obtain ⟨P, hP0, hP⟩ := σ.exists_norm_coordinateEquiv_layerProjection_le ⟨n, hn⟩
    obtain ⟨Q, hQ0, hQ⟩ := σ.exists_norm_coordinateEquiv_layer_one_le
    obtain ⟨M, hM0, hM⟩ := σ.exists_norm_coordinateMul_sub_le h2 (∑ i : Fin σ.step, |C i|) Q
    have hτR : ∀ v : List (σ.layer 1), σ.polygonLength v ≤ 1 →
        ‖coordinateEquiv 𝔤 (σ.layerTruncation n (σ.groupProduct (v.map Subtype.val)))‖ ≤
          ∑ i : Fin σ.step, |C i| := by
      intro v hv
      rw [layerTruncation, map_sum]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
        (hC i (Finset.mem_filter.1 hi).2 v hv).trans (le_abs_self _)).trans ?_)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => abs_nonneg _)
    have hK0 : 0 ≤ P * M * Q := by positivity
    have step : ∀ v : List (σ.layer 1), σ.polygonLength v ≤ 1 →
        ‖coordinateEquiv 𝔤 (σ.layerProjection ⟨n, hn⟩ (σ.groupProduct (v.map Subtype.val)))‖ ≤
          P * M * Q * σ.polygonLength v := by
      intro v
      induction v using List.reverseRecOn with
      | nil => intro _; simp [groupProduct, polygonLength]
      | append_singleton v w ihv =>
        intro hv
        have hw0 := Real.sqrt_nonneg (σ.inner w w)
        have hlen : σ.polygonLength (v ++ [w]) =
            σ.polygonLength v + Real.sqrt (σ.inner w w) := by
          rw [σ.polygonLength_append, σ.polygonLength_singleton]
        have hv' : σ.polygonLength v ≤ 1 := by linarith
        have hwle : Real.sqrt (σ.inner w w) ≤ 1 := by linarith [σ.polygonLength_nonneg v]
        have hτ := hτR v hv'
        have hih := ihv hv'
        obtain ⟨z, hz⟩ : ∃ z, σ.groupProduct (v.map Subtype.val) = z := ⟨_, rfl⟩
        rw [hz] at hτ hih
        have hprod : σ.groupProduct ((v ++ [w]).map Subtype.val) =
            bchProduct σ.step z w := by
          rw [List.map_append, σ.groupProduct_append h2, hz, List.map_singleton,
            σ.groupProduct_singleton h2]
        have hD := σ.bchProduct_sub_sub_mem h2 (σ.sub_layerTruncation_mem n z) (w : 𝔤)
        have hπD := σ.layerProjection_eq_zero_of_mem (j := ⟨n, hn⟩)
          (by show n + 2 ≤ n + 1 + 1; omega) hD
        rw [map_sub, map_sub, map_sub, sub_eq_zero] at hπD
        have hsplit : σ.layerProjection ⟨n, hn⟩ (bchProduct σ.step z w) =
            σ.layerProjection ⟨n, hn⟩ z + σ.layerProjection ⟨n, hn⟩
              (bchProduct σ.step (σ.layerTruncation n z) w - σ.layerTruncation n z) := by
          rw [map_sub, ← hπD]; abel
        have hew : ‖coordinateEquiv 𝔤 (w : 𝔤)‖ ≤ Q := by
          have := hQ w
          nlinarith
        have hinc : ‖coordinateEquiv 𝔤 (σ.layerProjection ⟨n, hn⟩
            (bchProduct σ.step (σ.layerTruncation n z) w - σ.layerTruncation n z))‖ ≤
            P * M * Q * Real.sqrt (σ.inner w w) := by
          refine (hP _).trans ?_
          rw [map_sub, σ.coordinateEquiv_bchProduct]
          have h1 := hM (coordinateEquiv 𝔤 (σ.layerTruncation n z))
            (coordinateEquiv 𝔤 (w : 𝔤)) hτ hew
          calc P * ‖σ.coordinateMul (coordinateEquiv 𝔤 (σ.layerTruncation n z))
                (coordinateEquiv 𝔤 (w : 𝔤)) - coordinateEquiv 𝔤 (σ.layerTruncation n z)‖
              ≤ P * (M * ‖coordinateEquiv 𝔤 (w : 𝔤)‖) := mul_le_mul_of_nonneg_left h1 hP0
            _ ≤ P * (M * (Q * Real.sqrt (σ.inner w w))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQ w) hM0) hP0
            _ = P * M * Q * Real.sqrt (σ.inner w w) := by ring
        rw [hprod, hsplit, map_add, hlen]
        refine (norm_add_le _ _).trans ?_
        linarith
    refine ⟨fun j => if (j : ℕ) < n then C j else P * M * Q, fun j hj v hv => ?_⟩
    beta_reduce
    by_cases hjlt : (j : ℕ) < n
    · rw [ite_eq_left hjlt]
      exact hC j hjlt v hv
    · rw [ite_eq_right hjlt]
      have hj : j = ⟨n, hn⟩ := Fin.ext (by show (j : ℕ) = n; omega)
      subst hj
      refine (step v hv).trans ?_
      nlinarith [σ.polygonLength_nonneg v]

theorem exists_norm_layerProjection_le : ∃ C : Fin σ.step → ℝ, ∀ (j : Fin σ.step) (y : 𝔤),
    ‖coordinateEquiv 𝔤 (σ.layerProjection j y)‖ ≤
      C j * carnotCaratheodoryDist σ 0 y ^ ((j : ℕ) + 1) := by
  obtain ⟨C, hC⟩ := σ.exists_norm_layerProjection_groupProduct_le h2 σ.step
  refine ⟨C, fun j y => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, carnotCaratheodoryDist σ 0 y = δ := ⟨_, rfl⟩
  rw [hδ]
  have hδ0 : 0 ≤ δ := hδ ▸ σ.carnotCaratheodoryDist_nonneg 0 y
  have key : ∀ ℓ : ℝ, δ < ℓ →
      ‖coordinateEquiv 𝔤 (σ.layerProjection j y)‖ ≤ C j * ℓ ^ ((j : ℕ) + 1) := by
    intro ℓ hℓ
    have hℓ0 : 0 < ℓ := lt_of_le_of_lt hδ0 hℓ
    have hdil := σ.carnotCaratheodoryDist_zero_dilation h2 (inv_pos.2 hℓ0) y
    rw [hδ] at hdil
    have hlt : ℓ⁻¹ * δ < 1 := by
      rw [inv_mul_lt_iff₀ hℓ0, mul_one]; exact hℓ
    obtain ⟨v, hv, hvl⟩ := σ.exists_polygonLength_lt h2 (x := 0) (y := σ.dilation ℓ⁻¹ y)
      (sub_pos.2 hlt)
    rw [hdil, add_sub_cancel] at hvl
    have hb := hC j j.2 v hvl.le
    have hgp : σ.groupProduct (v.map Subtype.val) = σ.dilation ℓ⁻¹ y := hv
    rw [hgp, σ.layerProjection_dilation, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (pow_pos (inv_pos.2 hℓ0) _), inv_pow] at hb
    have hpos : 0 < ℓ ^ ((j : ℕ) + 1) := pow_pos hℓ0 _
    rw [inv_mul_le_iff₀ hpos] at hb
    linarith [mul_comm (C j) (ℓ ^ ((j : ℕ) + 1))]
  have hcont : Tendsto (fun ℓ : ℝ => C j * ℓ ^ ((j : ℕ) + 1)) (𝓝[>] δ)
      (𝓝 (C j * δ ^ ((j : ℕ) + 1))) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((continuous_const.mul (continuous_pow _)).tendsto δ)
  exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun ℓ hℓ => key ℓ hℓ)

theorem eq_zero_of_carnotCaratheodoryDist_eq_zero {y : 𝔤}
    (hy : carnotCaratheodoryDist σ 0 y = 0) : y = 0 := by
  obtain ⟨C, hC⟩ := σ.exists_norm_layerProjection_le h2
  rw [← σ.sum_layerProjection y]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := hC j y
  rw [hy, zero_pow (by omega), mul_zero] at h
  exact (coordinateEquiv 𝔤).map_eq_zero_iff.1 (norm_le_zero_iff.1 h)

theorem carnotCaratheodoryDist_pos {x y : 𝔤} (hxy : x ≠ y) :
    0 < carnotCaratheodoryDist σ x y := by
  refine lt_of_le_of_ne (σ.carnotCaratheodoryDist_nonneg x y) fun h => hxy ?_
  rw [σ.carnotCaratheodoryDist_eq_zero_bchProduct h2] at h
  have h0 := σ.eq_zero_of_carnotCaratheodoryDist_eq_zero h2 h.symm
  have := congrArg (bchProduct σ.step x) h0
  rwa [← σ.bchProduct_assoc, σ.bchProduct_neg_right (by omega),
    σ.bchProduct_zero_left' (by omega), σ.bchProduct_zero_right' (by omega), eq_comm] at this

theorem exists_norm_coordinateEquiv_le : ∃ C : ℝ, ∀ y : 𝔤,
    ‖coordinateEquiv 𝔤 y‖ ≤
      C * ∑ j : Fin σ.step, carnotCaratheodoryDist σ 0 y ^ ((j : ℕ) + 1) := by
  obtain ⟨C, hC⟩ := σ.exists_norm_layerProjection_le h2
  refine ⟨∑ j, |C j|, fun y => ?_⟩
  have hd0 := σ.carnotCaratheodoryDist_nonneg 0 y
  conv_lhs => rw [← σ.sum_layerProjection y, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun j _ => (hC j y).trans ?_
  have hd := pow_nonneg hd0 ((j : ℕ) + 1)
  calc C j * carnotCaratheodoryDist σ 0 y ^ ((j : ℕ) + 1)
      ≤ |C j| * carnotCaratheodoryDist σ 0 y ^ ((j : ℕ) + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hd
    _ ≤ ∑ i : Fin σ.step, |C j| * carnotCaratheodoryDist σ 0 y ^ ((i : ℕ) + 1) :=
        Finset.single_le_sum
          (f := fun i : Fin σ.step => |C j| * carnotCaratheodoryDist σ 0 y ^ ((i : ℕ) + 1))
          (fun i _ => mul_nonneg (abs_nonneg _) (pow_nonneg hd0 _)) (Finset.mem_univ j)

end Stratification

end B0206.Base

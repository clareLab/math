module

public import B0206.Dual.Transfer

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

noncomputable section

variable (T : NormedForest)

def blockSum (U : Finset T.Node) (w : T.Node) (μ : T.DualFamily) : StrongDual ℝ (T.X w) :=
  ∑ v ∈ Finset.univ.filter (fun v => blockTop T.toForestShape U v = w),
    (μ v).comp (T.transfer v w)

theorem blockSum_add (U : Finset T.Node) (w : T.Node) (μ ν : T.DualFamily) :
    blockSum T U w (μ + ν) = blockSum T U w μ + blockSum T U w ν := by
  simp [blockSum, ContinuousLinearMap.add_comp, Finset.sum_add_distrib]

theorem blockSum_smul (U : Finset T.Node) (w : T.Node) (c : ℝ) (μ : T.DualFamily) :
    blockSum T U w (c • μ) = c • blockSum T U w μ := by
  simp [blockSum, ContinuousLinearMap.smul_comp, Finset.smul_sum]

theorem phi_eq_blockSum_add (U : Finset T.Node) {w : T.Node}
    (hw : blockTop T.toForestShape U w = w) (μ : T.DualFamily) :
    T.phi μ w = blockSum T U w μ + ∑ c ∈ children U w, (T.phi μ c).comp (T.transfer c w) := by
  ext x
  simp only [NormedForest.phi, blockSum, add_apply,
    sum_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_filter, Finset.sum_comm (s := children U w), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : blockTop T.toForestShape U v = w
  · rw [ite_eq_left hv, Finset.sum_eq_zero fun c hc => by
      rw [transfer_eq_zero_of_not_isAncestor T c v
        (not_isAncestor_of_mem_children_of_blockTop hc hv)]
      simp, add_zero]
  · rw [ite_eq_right hv, zero_add]
    by_cases hwv : T.IsAncestor w v
    · obtain ⟨c0, hc0, hc0v⟩ := exists_mem_children_isAncestor hw v hwv hv
      rw [Finset.sum_eq_single c0 (fun c hc hne => by
          rw [transfer_eq_zero_of_not_isAncestor T c v fun hcv =>
            hne (eq_of_mem_children_isAncestor hc hc0 hcv hc0v)]
          simp) (fun h => absurd hc0 h),
        transfer_comp T w c0 v (isAncestor_of_mem_children hc0) hc0v]
      rfl
    · rw [transfer_eq_zero_of_not_isAncestor T w v hwv, Finset.sum_eq_zero fun c hc => by
        rw [transfer_eq_zero_of_not_isAncestor T c v fun hcv =>
          hwv (isAncestor_trans _ (isAncestor_of_mem_children hc) hcv)]
        simp]
      simp

theorem norm_phi_le_dualB (μ : T.DualFamily) (u : T.Node) : ‖T.phi μ u‖ ≤ T.dualB μ :=
  le_ciSup (f := fun u => ‖T.phi μ u‖) (Set.finite_range _).bddAbove u

theorem dualB_nonneg (μ : T.DualFamily) : 0 ≤ T.dualB μ :=
  Real.iSup_nonneg fun _ => norm_nonneg _

theorem norm_blockSum_le_dualB (hT : T.TransferLE 2) (U : Finset T.Node) {w : T.Node}
    (hw : blockTop T.toForestShape U w = w) (μ : T.DualFamily) :
    ‖blockSum T U w μ‖ ≤ 2 * blockWeight U w * T.dualB μ := by
  have h := phi_eq_blockSum_add T U hw μ
  have hZ : blockSum T U w μ =
      T.phi μ w - ∑ c ∈ children U w, (T.phi μ c).comp (T.transfer c w) := by
    rw [h, add_sub_cancel_right]
  have hB := dualB_nonneg T μ
  calc ‖blockSum T U w μ‖
      ≤ ‖T.phi μ w‖ + ∑ c ∈ children U w, ‖(T.phi μ c).comp (T.transfer c w)‖ := by
        rw [hZ]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ T.dualB μ + ∑ c ∈ children U w, 2 * T.dualB μ := by
        refine add_le_add (norm_phi_le_dualB T μ w) (Finset.sum_le_sum fun c _ => ?_)
        calc ‖(T.phi μ c).comp (T.transfer c w)‖ ≤ ‖T.phi μ c‖ * ‖T.transfer c w‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ T.dualB μ * 2 :=
              mul_le_mul (norm_phi_le_dualB T μ c) (hT c w) (norm_nonneg _) hB
          _ = 2 * T.dualB μ := mul_comm _ _
    _ ≤ 2 * blockWeight U w * T.dualB μ := by
        rw [Finset.sum_const, nsmul_eq_mul, blockWeight]
        push_cast
        nlinarith

theorem sum_norm_blockSum_le_dualA (hT : T.TransferLE 2) (U : Finset T.Node)
    (μ : T.DualFamily) : ∑ w ∈ tops U, ‖blockSum T U w μ‖ ≤ 2 * T.dualA μ := by
  calc ∑ w ∈ tops U, ‖blockSum T U w μ‖
      ≤ ∑ w ∈ tops U, ∑ v ∈ Finset.univ.filter (fun v => blockTop T.toForestShape U v = w),
          2 * ‖μ v‖ := by
        refine Finset.sum_le_sum fun w _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun v _ => ?_)
        calc ‖(μ v).comp (T.transfer v w)‖ ≤ ‖μ v‖ * ‖T.transfer v w‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖μ v‖ * 2 := mul_le_mul_of_nonneg_left (hT v w) (norm_nonneg _)
          _ = 2 * ‖μ v‖ := mul_comm _ _
    _ = 2 * T.dualA μ := by
        rw [← sum_eq_sum_tops U, NormedForest.dualA, Finset.mul_sum]

theorem sum_pair_eq_sum_blockSum {n : ℕ} (U : Finset T.Node) (M : Fin n → T.DualFamily)
    (e : Fin n → T.Family)
    (he : ∀ i v, e i v = T.transfer v (blockTop T.toForestShape U v)
      (e i (blockTop T.toForestShape U v))) :
    ∑ i, T.pair (M i) (e i) = ∑ w ∈ tops U, ∑ i, blockSum T U w (M i) (e i w) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold NormedForest.pair
  rw [sum_eq_sum_tops U]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [blockSum, sum_apply, ContinuousLinearMap.comp_apply]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h := he i v
  rw [(Finset.mem_filter.1 hv).2] at h
  rw [h]

end

end B0206.Dual

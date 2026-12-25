module

public import B0083.DegreeReduction.Basic
public import B0073.Code.Contraction

@[expose] public section

namespace B0083

open B0073 B0073.Network

namespace Network

open Classical

noncomputable section

theorem sum_ite_fiber {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β] (ψ : α → β)
    (a : α) (b : β) (x : ℝ) :
    ∑ w, (if ψ w = b then (if a = w then x else 0) else 0) = if ψ a = b then x else 0 := by
  rw [Finset.sum_eq_single a (fun w _ hw => by simp [Ne.symm hw])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp

theorem isMulticommodityFlow_contract {M M' : Network} (ψ : M.V → M'.V) (ι : M'.E → M.E)
    (κ : M.S ≃ M'.S) (hι : Function.Injective ι)
    (h1 : ∀ e', M'.ends e' = (ψ (M.ends (ι e')).1, ψ (M.ends (ι e')).2))
    (h2 : ∀ e ∉ Set.range ι, ψ (M.ends e).1 = ψ (M.ends e).2)
    (hcap : ∀ e', M.cap (ι e') ≤ M'.cap e') (hsrc : ∀ i, M'.src (κ i) = ψ (M.src i))
    (hsnk : ∀ i, M'.snk (κ i) = ψ (M.snk i)) {r : ℝ} {f : M.S → M.E → Bool → ℝ}
    (hf : M.IsMulticommodityFlow r f) :
    M'.IsMulticommodityFlow r (fun i' e' b => f (κ.symm i') (ι e') b) := by
  have hflow : ∀ i w, M.netOutflow (f i) w =
      (if M.src i = w then r else 0) - (if M.snk i = w then r else 0) := fun i w => by
    rw [hf.2.2 i w]
    congr 1 <;> exact if_congr eq_comm rfl rfl
  refine ⟨fun i' e' b => hf.1 _ _ _, fun e' => ?_, fun i' v' => ?_⟩
  · have h := hf.2.1 (ι e')
    have hc : ((M.cap (ι e') : ℕ) : ℝ) ≤ M'.cap e' := by exact_mod_cast hcap e'
    calc ∑ i', (f (κ.symm i') (ι e') true + f (κ.symm i') (ι e') false)
        = ∑ i, (f i (ι e') true + f i (ι e') false) :=
          Equiv.sum_comp κ.symm (fun i => f i (ι e') true + f i (ι e') false)
      _ ≤ M.cap (ι e') := h
      _ ≤ M'.cap e' := hc
  · have key : ∑ w, (if ψ w = v' then M.netOutflow (f (κ.symm i')) w else 0) =
        M'.netOutflow (fun e' b => f (κ.symm i') (ι e') b) v' := by
      unfold netOutflow
      calc ∑ w, (if ψ w = v' then ∑ e, (f (κ.symm i') e true - f (κ.symm i') e false) *
            ((if (M.ends e).1 = w then 1 else 0) - (if (M.ends e).2 = w then 1 else 0)) else 0)
          = ∑ w, ∑ e, (f (κ.symm i') e true - f (κ.symm i') e false) *
            ((if ψ w = v' then (if (M.ends e).1 = w then 1 else 0) else 0) -
              (if ψ w = v' then (if (M.ends e).2 = w then 1 else 0) else 0)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs <;> simp
        _ = ∑ e, ∑ w, (f (κ.symm i') e true - f (κ.symm i') e false) *
            ((if ψ w = v' then (if (M.ends e).1 = w then 1 else 0) else 0) -
              (if ψ w = v' then (if (M.ends e).2 = w then 1 else 0) else 0)) :=
            Finset.sum_comm
        _ = ∑ e, (f (κ.symm i') e true - f (κ.symm i') e false) *
            ((if ψ (M.ends e).1 = v' then 1 else 0) - (if ψ (M.ends e).2 = v' then 1 else 0)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_ite_fiber, sum_ite_fiber]
        _ = ∑ e', (f (κ.symm i') (ι e') true - f (κ.symm i') (ι e') false) *
            ((if (M'.ends e').1 = v' then 1 else 0) - (if (M'.ends e').2 = v' then 1 else 0)) := by
            refine (Fintype.sum_of_injective ι hι _ _ ?_ ?_).symm
            · intro e he
              rw [h2 e he, sub_self, mul_zero]
            · intro e'
              simp only [h1 e']
    have rhs : ∑ w, (if ψ w = v' then M.netOutflow (f (κ.symm i')) w else 0) =
        (if ψ (M.src (κ.symm i')) = v' then r else 0) -
          (if ψ (M.snk (κ.symm i')) = v' then r else 0) := by
      calc ∑ w, (if ψ w = v' then M.netOutflow (f (κ.symm i')) w else 0)
          = ∑ w, ((if ψ w = v' then (if M.src (κ.symm i') = w then r else 0) else 0) -
              (if ψ w = v' then (if M.snk (κ.symm i') = w then r else 0) else 0)) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [hflow (κ.symm i') w]
            split_ifs <;> simp
        _ = _ := by rw [Finset.sum_sub_distrib, sum_ite_fiber, sum_ite_fiber]
    have hs : ψ (M.src (κ.symm i')) = M'.src i' := by rw [← hsrc, Equiv.apply_symm_apply]
    have ht : ψ (M.snk (κ.symm i')) = M'.snk i' := by rw [← hsnk, Equiv.apply_symm_apply]
    show M'.netOutflow (fun e' b => f (κ.symm i') (ι e') b) v' = _
    rw [← key, rhs, hs, ht]
    congr 1 <;> exact if_congr eq_comm rfl rfl

variable {N : Network}

theorem contractVertex_degreeReductionEnds_of_not_mem_range {e : DegreeReductionEdge N}
    (he : e ∉ Set.range Sum.inl) :
    contractVertex N (degreeReductionEnds N e).1 =
      contractVertex N (degreeReductionEnds N e).2 := by
  rcases e with e | x
  · exact (he ⟨e, rfl⟩).elim
  · exact contractVertex_degreeReductionEnds_of_none rfl

theorem fractionalFlowRate_degreeReduction_le (hcap : ∀ e, N.cap e = 1) :
    (degreeReduction N).fractionalFlowRate ≤ N.fractionalFlowRate := by
  unfold fractionalFlowRate
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun ⟨f, hf⟩ => ?_
  exact le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le
    ⟨_, isMulticommodityFlow_contract (M := degreeReduction N) (M' := N) (contractVertex N) Sum.inl
      (Equiv.refl _) Sum.inl_injective (fun e' => (contractVertex_degreeReductionEnds_inl e').symm)
      (fun _ he => contractVertex_degreeReductionEnds_of_not_mem_range he)
      (fun e' => (hcap e').ge) (fun _ => rfl) (fun _ => rfl) hf⟩ le_rfl))

theorem achievesRate_of_degreeReduction (hcap : ∀ e, N.cap e = 1) {K : Type*} [Field K] {m n : ℕ}
    (h : (degreeReduction N).AchievesRate K m n) : N.AchievesRate K m n := by
  obtain ⟨C, hC, hload⟩ := h
  refine ⟨C.flatMap (contractTransmission (contractEdge N)),
    isLinearCode_contract (ψ := contractVertex N) ?_ ?_ (fun _ => rfl) (fun _ => rfl) hC,
    fun e => ?_⟩
  · intro e e' he
    obtain rfl := (contractEdge_eq_some_iff e e').mp he
    exact (contractVertex_degreeReductionEnds_inl e').symm
  · intro e he
    exact contractVertex_degreeReductionEnds_of_none he
  · rw [load_contract Sum.inl (fun e e' => contractEdge_eq_some_iff e e') C e, hcap e]
    exact hload (Sum.inl e)

theorem linearCodingCapacity_degreeReduction_le (hcap : ∀ e, N.cap e = 1) (K : Type*) [Field K] :
    (degreeReduction N).linearCodingCapacity K ≤ N.linearCodingCapacity K := by
  unfold linearCodingCapacity
  exact iSup₂_le fun k n => iSup₂_le fun hn h =>
    le_iSup₂_of_le k n (le_iSup₂_of_le hn (achievesRate_of_degreeReduction hcap h) le_rfl)

end

end Network

end B0083

module

public import B0206.Dual.BlockSums
public import B0206.Dual.Holder

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

noncomputable section

def finLpNorm {E : Type*} [NormedAddCommGroup E] {n : ℕ} (q : ℝ) (y : Fin n → E) : ℝ :=
  (∑ i, ‖y i‖ ^ q) ^ (1 / q)

section FinLpNorm

variable {E : Type*} [NormedAddCommGroup E] {n : ℕ} {q : ℝ}

theorem finLpNorm_nonneg (q : ℝ) (y : Fin n → E) : 0 ≤ finLpNorm q y := lp_nonneg q y

theorem finLpNorm_zero (hq : 0 < q) : finLpNorm q (0 : Fin n → E) = 0 := lp_zero hq

theorem norm_le_finLpNorm (hq : 0 < q) (y : Fin n → E) (i : Fin n) : ‖y i‖ ≤ finLpNorm q y :=
  norm_le_lp hq y i

theorem finLpNorm_add_le (hq : 1 ≤ q) (y z : Fin n → E) :
    finLpNorm q (y + z) ≤ finLpNorm q y + finLpNorm q z := lp_add_le hq y z

theorem finLpNorm_sum_le (hq : 1 ≤ q) {ι : Type*} (s : Finset ι) (y : ι → Fin n → E) :
    finLpNorm q (∑ x ∈ s, y x) ≤ ∑ x ∈ s, finLpNorm q (y x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finLpNorm_zero (zero_lt_one.trans_le hq)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (finLpNorm_add_le hq _ _).trans (add_le_add le_rfl ih)

theorem finLpNorm_map_le [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hq : 0 < q) (L : E →L[ℝ] F) {c : ℝ} (hc : 0 ≤ c) (hL : ‖L‖ ≤ c) (y : Fin n → E) :
    finLpNorm q (fun i => L (y i)) ≤ c * finLpNorm q y := by
  unfold finLpNorm
  calc (∑ i, ‖L (y i)‖ ^ q) ^ (1 / q) ≤ (∑ i, ‖c • y i‖ ^ q) ^ (1 / q) := by
        refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) ?_ hq.le)
          (one_div_nonneg.2 hq.le)
        rw [norm_smul, Real.norm_of_nonneg hc]
        exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    _ = |c| * (∑ i, ‖y i‖ ^ q) ^ (1 / q) := lp_smul hq c y
    _ = c * (∑ i, ‖y i‖ ^ q) ^ (1 / q) := by rw [abs_of_nonneg hc]

end FinLpNorm

variable (T : NormedForest) {n : ℕ}

def segmentDiff (F : Fin n → T.Family) (u v : T.Node) : Fin n → T.X v :=
  fun i => ∑ x ∈ T.segment u v, T.transfer v x (T.increment (F i) x)

theorem finLpNorm_segmentDiff_le (hT : T.TransferLE 2) {q : ℝ} (hq : 1 ≤ q)
    (F : Fin n → T.Family) (u v : T.Node) :
    finLpNorm q (segmentDiff T F u v) ≤
      2 * ∑ x ∈ T.segment u v, finLpNorm q fun i => T.increment (F i) x := by
  have h : segmentDiff T F u v =
      ∑ x ∈ T.segment u v, fun i => T.transfer v x (T.increment (F i) x) := by
    funext i
    simp [segmentDiff, Finset.sum_apply]
  rw [h, Finset.mul_sum]
  exact (finLpNorm_sum_le hq _ _).trans (Finset.sum_le_sum fun x _ =>
    finLpNorm_map_le (zero_lt_one.trans_le hq) _ zero_le_two (hT v x) _)

theorem card_mul_lt_of_pairwiseDisjoint (hT : T.TransferLE 2) {q : ℝ} (hq : 1 ≤ q)
    (F : Fin n → T.Family) {t : ℝ} (ht : 0 < t) (hA : T.tensorA q n F ≤ t) {δ : ℝ}
    (D : Finset (T.Node × T.Node))
    (hD : ∀ I ∈ D, δ < finLpNorm q (segmentDiff T F I.1 I.2))
    (hdisj : (D : Set (T.Node × T.Node)).PairwiseDisjoint fun I => T.segment I.1 I.2) :
    (D.card : ℝ) * δ < 2 * t := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hne
  · simp
    linarith
  have ha : ∀ x, 0 ≤ finLpNorm q fun i => T.increment (F i) x :=
    fun x => finLpNorm_nonneg _ _
  calc (D.card : ℝ) * δ = ∑ I ∈ D, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < ∑ I ∈ D, finLpNorm q (segmentDiff T F I.1 I.2) := Finset.sum_lt_sum_of_nonempty hne hD
    _ ≤ ∑ I ∈ D, 2 * ∑ x ∈ T.segment I.1 I.2, finLpNorm q fun i => T.increment (F i) x :=
        Finset.sum_le_sum fun I _ => finLpNorm_segmentDiff_le T hT hq F I.1 I.2
    _ = 2 * ∑ x ∈ D.biUnion (fun I => T.segment I.1 I.2),
          finLpNorm q fun i => T.increment (F i) x := by
        rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    _ ≤ 2 * ∑ x, finLpNorm q fun i => T.increment (F i) x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ _) fun x _ _ => ha x) zero_le_two
    _ ≤ 2 * t := mul_le_mul_of_nonneg_left hA zero_le_two

def approx (U : Finset T.Node) (F : Fin n → T.Family) : Fin n → T.Family :=
  fun i v => if blockTop T.toForestShape U v ∈ U then
    T.transfer v (blockTop T.toForestShape U v) (F i (blockTop T.toForestShape U v)) else 0

theorem approx_empty (F : Fin n → T.Family) : approx T ∅ F = 0 := by
  funext i v
  simp [approx]

theorem approx_eq_transfer {U U' : Finset T.Node} (hU : U' ⊆ U) (F : Fin n → T.Family)
    (i : Fin n) (v : T.Node) :
    approx T U' F i v = T.transfer v (blockTop T.toForestShape U v)
      (approx T U' F i (blockTop T.toForestShape U v)) := by
  have ht' := blockTop_of_subset hU v
  unfold approx
  rw [ht']
  split_ifs with h
  · rw [transfer_comp T _ (blockTop T.toForestShape U v) v
      (isAncestor_blockTop U' _) (isAncestor_blockTop U v)]
    rfl
  · simp

theorem approx_of_mem {U : Finset T.Node} (F : Fin n → T.Family) (i : Fin n) {w : T.Node}
    (hw : w ∈ U) : approx T U F i w = F i w := by
  unfold approx
  rw [blockTop_of_mem hw, ite_eq_left hw, transfer_self]
  rfl

theorem approx_of_not_mem {U U' : Finset T.Node} (hU : U' ⊆ U) (F : Fin n → T.Family)
    (i : Fin n) {w : T.Node} (hw : blockTop T.toForestShape U w = w) (hwU : w ∉ U) :
    approx T U' F i w = 0 := by
  have hroot : T.parent w = none := by
    have := blockTop_mem_or_parent_eq_none U w
    rw [hw] at this
    exact this.resolve_left hwU
  have hwU' : w ∉ U' := fun h => hwU (hU h)
  unfold approx
  rw [blockTop_of_parent_eq_none hwU' hroot, ite_eq_right hwU']

theorem finLpNorm_sub_approx_le {q : ℝ} (hq : 0 < q) (F : Fin n → T.Family) (U : Finset T.Node)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hhit : ∀ u v, T.IsAncestor u v → δ < finLpNorm q (segmentDiff T F u v) →
      ∃ x ∈ U, x ∈ T.segment u v) (v : T.Node) :
    finLpNorm q (fun i => F i v - approx T U F i v) ≤ δ := by
  obtain ⟨w, hw⟩ : ∃ w, blockTop T.toForestShape U v = w := ⟨_, rfl⟩
  have hwv : T.IsAncestor w v := hw ▸ isAncestor_blockTop U v
  by_cases hwU : w ∈ U
  · by_cases hwv' : w = v
    · subst hwv'
      have h0 : (fun i => F i w - approx T U F i w) = 0 := by
        funext i
        rw [approx_of_mem T F i hwU]
        simp
      rw [h0, finLpNorm_zero hq]
      exact hδ
    · obtain ⟨c, hc, hcv⟩ := exists_child_of_isAncestor _ w v hwv hwv'
      have heq : (fun i => F i v - approx T U F i v) = segmentDiff T F c v := by
        funext i
        unfold approx
        rw [hw, ite_eq_left hwU]
        exact (sum_segment_of_parent_eq_some T (F i) hcv hc).symm
      rw [heq]
      by_contra hlt
      obtain ⟨x, hxU, hx⟩ := hhit c v hcv (not_le.1 hlt)
      exact not_mem_of_mem_segment_child hw hc hx hxU
  · have hroot : T.parent w = none := by
      have := blockTop_mem_or_parent_eq_none U v
      rw [hw] at this
      exact this.resolve_left hwU
    have heq : (fun i => F i v - approx T U F i v) = segmentDiff T F w v := by
      funext i
      unfold approx
      rw [hw, ite_eq_right hwU, sub_zero]
      exact (sum_segment_of_parent_eq_none T (F i) hwv hroot).symm
    rw [heq]
    by_contra hlt
    obtain ⟨x, hxU, hx⟩ := hhit w v hwv (not_le.1 hlt)
    rw [← hw] at hx hwU
    exact not_mem_of_mem_segment_top hwU hx hxU

end

end B0206.Dual

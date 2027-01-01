module

public import B0206.Interpolation.Forest.Shape
public import B0206.Interpolation.Couple.EllOne
public import B0206.Interpolation.Couple.Equivalence

@[expose] public section

noncomputable section

namespace B0206.Interpolation

open Finset

section Transfer

variable (T : NormedForest)

theorem transfer_self (v : T.Node) : T.transfer v v = ContinuousLinearMap.id ℝ (T.X v) := by
  rw [NormedForest.transfer, dite_eq_left rfl]

theorem transfer_of_root {u v : T.Node} (hne : u ≠ v) (hv : T.parent v = none) :
    T.transfer v u = 0 := by
  rw [NormedForest.transfer, dite_eq_right hne]
  split
  · rfl
  · next w hw =>
    rw [hv] at hw
    cases hw

theorem transfer_of_parent {u v w : T.Node} (hne : u ≠ v) (hv : T.parent v = some w) :
    T.transfer v u = (T.edge v w hv).comp (T.transfer w u) := by
  rw [NormedForest.transfer, dite_eq_right hne]
  split
  · next h =>
    rw [hv] at h
    cases h
  · next w' hw' =>
    have h : w' = w := by
      rw [hv] at hw'
      exact (Option.some.inj hw').symm
    subst h
    rfl

theorem transfer_parent {v w : T.Node} (hv : T.parent v = some w) :
    T.transfer v w = T.edge v w hv := by
  have hne : w ≠ v := by
    intro h
    have := T.rank_lt v w hv
    rw [h] at this
    exact lt_irrefl _ this
  rw [transfer_of_parent T hne hv, transfer_self, ContinuousLinearMap.comp_id]

theorem transfer_eq_zero {u v : T.Node} (h : ¬ T.IsAncestor u v) : T.transfer v u = 0 := by
  induction hk : T.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    have hne : u ≠ v := fun h' => h (h' ▸ isAncestor_refl u)
    rcases hp : T.parent v with _ | w
    · exact transfer_of_root T hne hp
    · rw [transfer_of_parent T hne hp]
      have h' : ¬ T.IsAncestor u w := fun h'' => h (isAncestor_trans h'' (isAncestor_of_parent hp))
      rw [ih (T.rank w) (hk ▸ T.rank_lt v w hp) (v := w) h' rfl, ContinuousLinearMap.comp_zero]

theorem transfer_step {x v w : T.Node} (hv : T.parent v = some w) (hx : T.IsAncestor x w) :
    T.transfer v x = (T.edge v w hv).comp (T.transfer w x) := by
  have hne : x ≠ v := by
    intro h
    have h1 := rank_le_of_isAncestor hx
    have h2 := T.rank_lt v w hv
    rw [h] at h1
    omega
  exact transfer_of_parent T hne hv

end Transfer

section Increment

variable (T : NormedForest)

theorem increment_of_root {f : T.Family} {v : T.Node} (hv : T.parent v = none) :
    T.increment f v = f v := by
  unfold NormedForest.increment
  split
  · rfl
  · next u h =>
    rw [hv] at h
    cases h

theorem increment_of_parent {f : T.Family} {v u : T.Node} (hv : T.parent v = some u) :
    T.increment f v = f v - T.edge v u hv (f u) := by
  unfold NormedForest.increment
  split
  · next h =>
    rw [hv] at h
    cases h
  · next u' h =>
    have e : u' = u := by
      rw [hv] at h
      exact (Option.some.inj h).symm
    subst e
    rfl

theorem increment_add (f g : T.Family) (v : T.Node) :
    T.increment (f + g) v = T.increment f v + T.increment g v := by
  rcases hp : T.parent v with _ | u
  · simp only [increment_of_root T hp, Pi.add_apply]
  · simp only [increment_of_parent T hp, Pi.add_apply, map_add]
    abel

theorem increment_smul (c : ℝ) (f : T.Family) (v : T.Node) :
    T.increment (c • f) v = c • T.increment f v := by
  rcases hp : T.parent v with _ | u
  · simp only [increment_of_root T hp, Pi.smul_apply]
  · simp only [increment_of_parent T hp, Pi.smul_apply, map_smul, smul_sub]

theorem increment_sub (f g : T.Family) (v : T.Node) :
    T.increment (f - g) v = T.increment f v - T.increment g v := by
  rcases hp : T.parent v with _ | u
  · simp only [increment_of_root T hp, Pi.sub_apply]
  · simp only [increment_of_parent T hp, Pi.sub_apply, map_sub]
    abel

end Increment

section SegmentDifference

variable (T : NormedForest)

def segDiff (a v : T.Node) (f : T.Family) : T.X v :=
  f v - Option.elim (T.parent a) 0 fun b => T.transfer v b (f b)

theorem segDiff_of_root {a v : T.Node} (ha : T.parent a = none) (f : T.Family) :
    segDiff T a v f = f v := by
  simp [segDiff, ha]

theorem segDiff_of_parent {a v b : T.Node} (ha : T.parent a = some b) (f : T.Family) :
    segDiff T a v f = f v - T.transfer v b (f b) := by
  simp [segDiff, ha]

theorem segDiff_self (v : T.Node) (f : T.Family) : segDiff T v v f = T.increment f v := by
  rcases hp : T.parent v with _ | u
  · rw [segDiff_of_root T hp, increment_of_root T hp]
  · rw [segDiff_of_parent T hp, increment_of_parent T hp, transfer_parent T hp]

theorem segDiff_add (a v : T.Node) (f g : T.Family) :
    segDiff T a v (f + g) = segDiff T a v f + segDiff T a v g := by
  rcases hp : T.parent a with _ | b
  · simp only [segDiff_of_root T hp, Pi.add_apply]
  · simp only [segDiff_of_parent T hp, Pi.add_apply, map_add]
    abel

theorem segDiff_smul (a v : T.Node) (c : ℝ) (f : T.Family) :
    segDiff T a v (c • f) = c • segDiff T a v f := by
  rcases hp : T.parent a with _ | b
  · simp only [segDiff_of_root T hp, Pi.smul_apply]
  · simp only [segDiff_of_parent T hp, Pi.smul_apply, map_smul, smul_sub]

theorem segDiff_sub (a v : T.Node) (f g : T.Family) :
    segDiff T a v (f - g) = segDiff T a v f - segDiff T a v g := by
  rcases hp : T.parent a with _ | b
  · simp only [segDiff_of_root T hp, Pi.sub_apply]
  · simp only [segDiff_of_parent T hp, Pi.sub_apply, map_sub]
    abel

theorem segDiff_step {a v w : T.Node} (hv : T.parent v = some w) (ha : T.IsAncestor a w)
    (f : T.Family) : segDiff T a v f = T.increment f v + T.edge v w hv (segDiff T a w f) := by
  rw [increment_of_parent T hv]
  rcases hp : T.parent a with _ | b
  · rw [segDiff_of_root T hp, segDiff_of_root T hp]
    abel
  · rw [segDiff_of_parent T hp, segDiff_of_parent T hp, map_sub,
      transfer_step T hv (isAncestor_trans (isAncestor_of_parent hp) ha)]
    simp only [ContinuousLinearMap.comp_apply]
    abel

theorem segDiff_eq_sum {a v : T.Node} (ha : T.IsAncestor a v) (f : T.Family) :
    segDiff T a v f = ∑ x ∈ T.segment a v, T.transfer v x (T.increment f x) := by
  induction hk : T.rank v using Nat.strong_induction_on generalizing v with
  | _ k ih =>
    rcases isAncestor_iff.1 ha with rfl | ⟨w, hw, haw⟩
    · rw [segment_self, sum_singleton, transfer_self, segDiff_self]
      rfl
    · rw [segDiff_step T hw haw, ih (T.rank w) (hk ▸ T.rank_lt v w hw) haw rfl,
        segment_of_parent hw haw, sum_insert (not_mem_segment_of_parent hw), transfer_self,
        map_sum]
      congr 1
      refine sum_congr rfl fun x hx => ?_
      rw [transfer_step T hw (mem_segment.1 hx).2]
      rfl

theorem segDiff_root_eq {ρ v : T.Node} (hρ : T.parent ρ = none) (f : T.Family) :
    f v = segDiff T ρ v f :=
  (segDiff_of_root T hρ f).symm

theorem norm_segDiff_le_sum (hT : T.TransferLE 2) {a v : T.Node} (ha : T.IsAncestor a v)
    (f : T.Family) : ‖segDiff T a v f‖ ≤ 2 * ∑ x ∈ T.segment a v, ‖T.increment f x‖ := by
  rw [segDiff_eq_sum T ha, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  exact ((T.transfer v x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hT v x) (norm_nonneg _))

theorem norm_le_normB (f : T.Family) (v : T.Node) : ‖f v‖ ≤ T.normB f :=
  le_iSup_of_finite (fun v => ‖f v‖) v

theorem norm_segDiff_le_normB (hT : T.TransferLE 2) (a v : T.Node) (h : T.Family) :
    ‖segDiff T a v h‖ ≤ 3 * T.normB h := by
  have hB := norm_le_normB T h
  rcases hp : T.parent a with _ | b
  · rw [segDiff_of_root T hp]
    have := norm_nonneg (h v)
    linarith [hB v]
  · rw [segDiff_of_parent T hp]
    have h1 := norm_sub_le (h v) (T.transfer v b (h b))
    have h2 := ((T.transfer v b).le_opNorm (h b)).trans
      (mul_le_mul_of_nonneg_right (hT v b) (norm_nonneg _))
    linarith [hB v, hB b]

end SegmentDifference

section Norms

variable (T : NormedForest)

theorem isNormFun_normA : IsNormFun T.normA where
  nonneg f := sum_nonneg fun v _ => norm_nonneg _
  add_le f g := by
    unfold NormedForest.normA
    rw [← sum_add_distrib]
    exact sum_le_sum fun v _ => by rw [increment_add]; exact norm_add_le _ _
  smul c f := by
    unfold NormedForest.normA
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by rw [increment_smul, norm_smul, Real.norm_eq_abs]
  eq_zero f h := by
    have hΔ : ∀ v, T.increment f v = 0 := fun v =>
      norm_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun v _ => norm_nonneg _).1 h v (mem_univ v))
    funext v
    obtain ⟨ρ, hρ, hρv⟩ := exists_root v
    rw [segDiff_root_eq T hρ f, segDiff_eq_sum T hρv]
    simp [hΔ]

theorem isNormFun_normB : IsNormFun T.normB :=
  isNormFun_supNorm (κ := T.Node) (Y := T.X)

theorem norm_le_two_normA (hT : T.TransferLE 2) (f : T.Family) (v : T.Node) :
    ‖f v‖ ≤ 2 * T.normA f := by
  obtain ⟨ρ, hρ, hρv⟩ := exists_root v
  rw [segDiff_root_eq T hρ f]
  refine (norm_segDiff_le_sum T hT hρv f).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => norm_nonneg _

theorem normB_le_two_normA (hT : T.TransferLE 2) (f : T.Family) :
    T.normB f ≤ 2 * T.normA f :=
  iSup_le_of_le (fun v => norm_le_two_normA T hT f v)
    (mul_nonneg zero_le_two ((isNormFun_normA T).nonneg f))

theorem normB_le_two_wNorm (hT : T.TransferLE 2) {p : ℝ} (hp : 1 < p) (f : T.Family) :
    T.normB f ≤ 2 * T.wNorm p f := by
  have hA := isNormFun_normA T
  have hB := isNormFun_normB T
  have h1 : T.normB f / 2 ≤ kFun T.normA T.normB 1 f := by
    refine le_kFun fun g => ?_
    have e1 := normFun_le_add_sub hB f g
    have e2 := normB_le_two_normA T hT g
    have e3 := hB.nonneg (f - g)
    linarith
  have h2 := kTerm_le_kNorm hA hB hp 0 f
  rw [kTerm_zero] at h2
  have : kFun T.normA T.normB 1 f ≤ T.wNorm p f := h2
  linarith

theorem wNorm_le_normA (hT : T.TransferLE 2) {p : ℝ} (hp : 1 < p) (f : T.Family) :
    T.wNorm p f ≤ 2 * kappa p * T.normA f := by
  have hA := isNormFun_normA T
  have hB := isNormFun_normB T
  have hp0 : 0 < p := by linarith
  have h := kNorm_sum_le hA hB hp {0} (fun _ => f)
  rw [sum_singleton] at h
  have hJ : jSum T.normA T.normB p {0} (fun _ => f) = max (T.normA f) (T.normB f) := by
    unfold jSum jFun
    rw [sum_singleton]
    simp only [Int.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul]
    rw [← Real.rpow_mul (le_max_of_le_left (hA.nonneg f)), mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  rw [hJ] at h
  have hmax : max (T.normA f) (T.normB f) ≤ 2 * T.normA f :=
    max_le (by linarith [hA.nonneg f]) (normB_le_two_normA T hT f)
  have hk := (kappa_pos hp).le
  calc T.wNorm p f ≤ kappa p * max (T.normA f) (T.normB f) := h
    _ ≤ kappa p * (2 * T.normA f) := mul_le_mul_of_nonneg_left hmax hk
    _ = 2 * kappa p * T.normA f := by ring

end Norms

end B0206.Interpolation

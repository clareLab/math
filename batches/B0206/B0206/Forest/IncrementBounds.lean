module

public import B0206.Forest.TaylorFamilies
public import B0206.Forest.Packing
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace B0206.Forest

open B0206.Base

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤] {σ : Stratification 𝔤}

theorem sum_filter_lt_inv_zpow_le (s : Finset ℤ) (k : ℤ) :
    ∑ j ∈ s.filter (fun j => k < j), ((100 : ℝ) ^ (j - k))⁻¹ ≤ 1 / 99 := by
  have hterm : ∀ j ∈ s.filter (fun j => k < j),
      ((100 : ℝ) ^ (j - k))⁻¹ = (1 / 100 : ℝ) ^ ((j - k - 1).toNat + 1) := by
    intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    have e : j - k = (((j - k - 1).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
    conv_lhs => rw [e]
    rw [zpow_natCast, one_div, inv_pow]
  rw [Finset.sum_congr rfl hterm]
  have hinj : Set.InjOn (fun j : ℤ => (j - k - 1).toNat) (s.filter (fun j => k < j) : Set ℤ) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.1 ha).2
    have hb' := (Finset.mem_filter.1 hb).2
    simp only at hab
    omega
  rw [← Finset.sum_image (g := fun j : ℤ => (j - k - 1).toNat)
    (f := fun n : ℕ => (1 / 100 : ℝ) ^ (n + 1)) hinj]
  have hs : Summable fun n : ℕ => (1 / 100 : ℝ) ^ (n + 1) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      (add_left_injective 1)
  refine (hs.sum_le_tsum _ fun n _ => by positivity).trans (le_of_eq ?_)
  simp only [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

namespace NetTree

variable (N : NetTree σ) (P : TaylorData σ)

theorem bumpCoefficients_of_lt (c : CoordinateSpace 𝔤) {k : ℤ} (v : N.Node)
    (hv : N.level v < k) : N.bumpCoefficients P c k v = 0 := by
  simp only [bumpCoefficients]
  split_ifs with h
  · omega
  · rfl

theorem bumpCoefficients_of_le (c : CoordinateSpace 𝔤) {k : ℤ} (v : N.Node)
    (hv : k ≤ N.level v) : N.bumpCoefficients P c k v =
      P.coefficients (displacement σ k c (N.point v)) ((100 : ℝ) ^ (k - N.level v)) := by
  simp only [bumpCoefficients]
  split_ifs
  rw [scale_div_scale]

theorem increment_bumpCoefficients_of_lt (c : CoordinateSpace 𝔤) {k : ℤ}
    (v : N.Node) (hv : N.level v < k) :
    (N.normedForest P).increment (N.bumpCoefficients P c k) v = 0 := by
  rcases hpar : (N.normedForest P).parent v with _ | w
  · rw [increment_of_parent_eq_none _ _ hpar, bumpCoefficients_of_lt N P c v hv]
  · have hw := N.of_parentNode_eq_some hpar
    rw [increment_of_parent_eq_some _ _ hpar, bumpCoefficients_of_lt N P c v hv,
      bumpCoefficients_of_lt N P c w (by omega), map_zero, sub_zero]

theorem increment_bumpCoefficients_of_eq (c : CoordinateSpace 𝔤) {k : ℤ}
    (v : N.Node) (hv : N.level v = k) :
    (N.normedForest P).increment (N.bumpCoefficients P c k) v =
      P.coefficients (displacement σ k c (N.point v)) 1 := by
  rcases hpar : (N.normedForest P).parent v with _ | w
  · rw [increment_of_parent_eq_none _ _ hpar, bumpCoefficients_of_le N P c v hv.ge, hv, sub_self,
      zpow_zero]
  · have hw := N.of_parentNode_eq_some hpar
    rw [increment_of_parent_eq_some _ _ hpar, bumpCoefficients_of_le N P c v hv.ge,
      bumpCoefficients_of_lt N P c w (by omega), map_zero, sub_zero, hv, sub_self, zpow_zero]

theorem card_level_le (hsep : ∀ j, ∀ z ∈ N.net j, ∀ z' ∈ N.net j, z ≠ z' →
    scale j ≤ σ.coordinateDist z z') (h2 : 2 ≤ σ.step) (c : CoordinateSpace 𝔤) (j : ℤ) {R : ℝ}
    (hR : 0 < R) :
    ((Finset.univ.filter fun v : N.Node => N.level v = j ∧ σ.coordinateDist c (N.point v) < R).card
      : ℝ) ≤ (2 * R / scale j + 1) ^ homDim σ := by
  refine le_trans ?_ (card_le_of_separated σ h2 (N.net j) (scale_pos j) (hsep j) c hR)
  norm_cast
  refine Finset.card_le_card_of_injOn N.point (fun v hv => ?_) (fun v hv v' hv' he => ?_)
  · obtain ⟨h1, h3⟩ := (Finset.mem_filter.1 hv).2
    exact Finset.mem_filter.2 ⟨h1 ▸ N.point_mem v, h3⟩
  · have h1 := (Finset.mem_filter.1 hv).2.1
    have h1' := (Finset.mem_filter.1 hv').2.1
    apply Subtype.ext
    apply Sigma.ext
    · change N.level v = N.level v'
      rw [h1, h1']
    · exact heq_of_eq he

noncomputable def incrementBound (c : CoordinateSpace 𝔤) (k : ℤ) (v : N.Node) : ℝ :=
  (if N.level v = k ∧ σ.coordinateDist c (N.point v) < scale k then P.CT else 0) +
    (if k < N.level v ∧ σ.coordinateDist c (N.point v) < 4 * scale k then
      P.CR * ((100 : ℝ) ^ (k - N.level v + 1)) ^ (homDim σ + 1) else 0)

variable {P} (hP : Auxiliary.TaylorEstimates P) (h2 : 2 ≤ σ.step)
include hP h2

omit h2 in
theorem CT_nonneg : 0 ≤ P.CT := (norm_nonneg _).trans (norm_rec_one_le hP 0)

omit h2 in
theorem CR_nonneg : 0 ≤ P.CR := by
  have h := norm_rec_sub_trans_le hP 0 0 (by rw [coordinateDist_self]; norm_num) one_pos le_rfl
  rw [one_pow, mul_one] at h
  exact (norm_nonneg _).trans h

omit h2 in
theorem incrementBound_nonneg (c : CoordinateSpace 𝔤) (k : ℤ) (v : N.Node) :
    0 ≤ N.incrementBound P c k v := by
  have h1 := CT_nonneg hP
  have h3 := CR_nonneg hP
  unfold incrementBound
  refine add_nonneg ?_ ?_ <;> split_ifs <;>
    first | exact h1 | exact le_rfl | exact mul_nonneg h3 (by positivity)

omit hP in
theorem increment_bumpCoefficients_of_gt (c : CoordinateSpace 𝔤) {k : ℤ}
    (v w : N.Node) (hv : k < N.level v)
    (hpar : (N.normedForest P).parent v = some w) :
    (N.normedForest P).increment (N.bumpCoefficients P c k) v =
      P.coefficients (σ.coordinateMul (displacement σ k c (N.point w))
          (σ.coordinateDilation ((100 : ℝ) ^ (k - N.level w))
            (displacement σ (N.level w) (N.point w) (N.point v))))
          ((100 : ℝ) ^ (k - N.level w) / 100) -
        P.trans (displacement σ (N.level w) (N.point w) (N.point v)) (1 / 100)
          (P.coefficients (displacement σ k c (N.point w)) ((100 : ℝ) ^ (k - N.level w))) := by
  have hw := N.of_parentNode_eq_some hpar
  rw [increment_of_parent_eq_some _ _ hpar, bumpCoefficients_of_le N P c v hv.le,
    bumpCoefficients_of_le N P c w (by omega), coordinateMul_displacement σ h2]
  have e : (100 : ℝ) ^ (k - N.level v) = (100 : ℝ) ^ (k - N.level w) / 100 := by
    rw [hw.2.1, show k - (N.level v - 1) = (k - N.level v) + 1 by ring,
      zpow_add_one₀ (by norm_num)]
    ring
  rw [e]

theorem norm_increment_bumpCoefficients_le (c : CoordinateSpace 𝔤) {k : ℤ} (hk : N.bottom ≤ k)
    (v : N.Node) :
    ‖(N.normedForest P).increment (N.bumpCoefficients P c k) v‖ ≤ N.incrementBound P c k v := by
  have hb := N.incrementBound_nonneg hP c k v
  have hsk := scale_pos k
  have hpk : (0 : ℝ) < (100 : ℝ) ^ k := zpow_pos (by norm_num) _
  rcases lt_trichotomy (N.level v) k with hlt | heq | hgt
  · rw [N.increment_bumpCoefficients_of_lt P c v hlt, norm_zero]
    exact hb
  · rw [N.increment_bumpCoefficients_of_eq P c v heq]
    by_cases hd : σ.coordinateDist c (N.point v) < scale k
    · unfold incrementBound
      rw [ite_eq_left ⟨heq, hd⟩, ite_eq_right (by omega), add_zero]
      exact norm_rec_one_le hP _
    · rw [rec_eq_zero hP _ one_pos, norm_zero]
      · exact hb
      · rw [coordinateDist_zero_displacement σ h2, ← zpow_mul_scale k]
        exact mul_le_mul_of_nonneg_left (not_lt.1 hd) hpk.le
  · obtain ⟨w, hpar⟩ := N.parentNode_eq_some (lt_of_le_of_lt hk hgt)
    have hw := N.of_parentNode_eq_some hpar
    rw [N.increment_bumpCoefficients_of_gt h2 c v w hgt hpar]
    have hwv := N.coordinateDist_point_parent_lt hpar
    have hh : σ.coordinateDist 0 (displacement σ (N.level w) (N.point w) (N.point v)) ≤
        100 / 99 := by
      rw [coordinateDist_zero_displacement σ h2]
      have := zpow_mul_scale (N.level w)
      have hpw : (0 : ℝ) < (100 : ℝ) ^ N.level w := zpow_pos (by norm_num) _
      nlinarith [mul_lt_mul_of_pos_left hwv hpw]
    have hτ : (0 : ℝ) < (100 : ℝ) ^ (k - N.level w) := zpow_pos (by norm_num) _
    have hτ1 : (100 : ℝ) ^ (k - N.level w) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    by_cases hd : σ.coordinateDist c (N.point v) < 4 * scale k
    · unfold incrementBound
      rw [ite_eq_right (by omega), ite_eq_left ⟨hgt, hd⟩, zero_add,
        show k - N.level v + 1 = k - N.level w by rw [hw.2.1]; ring]
      exact norm_rec_sub_trans_le hP _ _ hh hτ hτ1
    · rw [rec_eq_trans hP _ _ hh hτ hτ1, sub_self, norm_zero]
      · exact hb
      · rw [coordinateDist_zero_displacement σ h2]
        have hsw : scale (N.level w) ≤ scale k := scale_le_scale (by omega)
        have htri := σ.coordinateDist_triangle h2 c (N.point w) (N.point v)
        have h3 : 3 * scale k ≤ σ.coordinateDist c (N.point w) := by linarith
        have := zpow_mul_scale k
        nlinarith [mul_le_mul_of_nonneg_left h3 hpk.le]

theorem normA_bumpCoefficients_le (hsep : ∀ j, ∀ z ∈ N.net j, ∀ z' ∈ N.net j, z ≠ z' →
    scale j ≤ σ.coordinateDist z z') (c : CoordinateSpace 𝔤) {k : ℤ} (hk : N.bottom ≤ k) :
    (N.normedForest P).normA (N.bumpCoefficients P c k) ≤
      3 ^ homDim σ * P.CT + 9 ^ homDim σ * P.CR * 100 ^ (homDim σ + 1) / 99 := by
  classical
  set Q := homDim σ
  have hCT := CT_nonneg hP
  have hCR := CR_nonneg hP
  have hsk := scale_pos k
  have hstep :
      (N.normedForest P).normA (N.bumpCoefficients P c k) ≤ ∑ v, N.incrementBound P c k v :=
    Finset.sum_le_sum fun v _ => N.norm_increment_bumpCoefficients_le hP h2 c hk v
  refine hstep.trans ?_
  simp only [incrementBound, Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hCT
    have h := N.card_level_le hsep h2 c k hsk
    rw [show 2 * scale k / scale k + 1 = 3 by field_simp; norm_num] at h
    exact h
  · rw [← Finset.sum_fiberwise_of_maps_to (g := N.level) (t := Finset.Icc N.bottom N.top)
      (fun v _ => Finset.mem_Icc.2 ⟨N.bottom_le_level v, N.level_le_top v⟩)]
    have hlev : ∀ j ∈ Finset.Icc N.bottom N.top,
        ∑ v ∈ Finset.univ.filter (fun v : N.Node => N.level v = j),
          (if k < N.level v ∧ σ.coordinateDist c (N.point v) < 4 * scale k then
            P.CR * ((100 : ℝ) ^ (k - N.level v + 1)) ^ (Q + 1) else 0) ≤
        if k < j then 9 ^ Q * P.CR * 100 ^ (Q + 1) * ((100 : ℝ) ^ (j - k))⁻¹ else 0 := by
      intro j _
      rw [Finset.sum_filter]
      have e : ∀ v : N.Node, (if N.level v = j then
          (if k < N.level v ∧ σ.coordinateDist c (N.point v) < 4 * scale k then
            P.CR * ((100 : ℝ) ^ (k - N.level v + 1)) ^ (Q + 1) else 0) else 0) =
          if N.level v = j ∧ k < j ∧ σ.coordinateDist c (N.point v) < 4 * scale k then
            P.CR * ((100 : ℝ) ^ (k - j + 1)) ^ (Q + 1) else 0 := by
        intro v
        by_cases h1 : N.level v = j
        · simp only [h1, true_and, ite_true]
        · simp only [h1, false_and, ite_false]
      simp only [e]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      split_ifs with hkj
      · have hx : (0 : ℝ) < (100 : ℝ) ^ (j - k) := zpow_pos (by norm_num) _
        have hcard := N.card_level_le hsep h2 c j (mul_pos (by norm_num : (0 : ℝ) < 4) hsk)
        have hfilt : (Finset.univ.filter fun v : N.Node => N.level v = j ∧ k < j ∧
            σ.coordinateDist c (N.point v) < 4 * scale k) =
            Finset.univ.filter fun v : N.Node => N.level v = j ∧
              σ.coordinateDist c (N.point v) < 4 * scale k := by
          ext v
          simp [hkj]
        rw [hfilt]
        have hratio : scale k / scale j = (100 : ℝ) ^ (j - k) := scale_div_scale k j
        have hge : (1 : ℝ) ≤ (100 : ℝ) ^ (j - k) := one_le_zpow₀ (by norm_num) (by omega)
        have h9 : 2 * (4 * scale k) / scale j + 1 ≤ 9 * (100 : ℝ) ^ (j - k) := by
          rw [show 2 * (4 * scale k) / scale j = 8 * (scale k / scale j) by ring, hratio]
          linarith
        have hcard' : ((Finset.univ.filter fun v : N.Node => N.level v = j ∧
            σ.coordinateDist c (N.point v) < 4 * scale k).card : ℝ) ≤
            (9 * (100 : ℝ) ^ (j - k)) ^ Q :=
          hcard.trans (pow_le_pow_left₀ (by
            have hj := scale_pos j
            exact (add_pos_of_nonneg_of_pos (div_nonneg (by linarith) hj.le) one_pos).le) h9 Q)
        have hpow : (100 : ℝ) ^ (k - j + 1) = 100 * ((100 : ℝ) ^ (j - k))⁻¹ := by
          rw [zpow_add_one₀ (by norm_num), ← zpow_neg, neg_sub, mul_comm]
        rw [hpow]
        calc ((Finset.univ.filter fun v : N.Node => N.level v = j ∧
              σ.coordinateDist c (N.point v) < 4 * scale k).card : ℝ) *
              (P.CR * (100 * ((100 : ℝ) ^ (j - k))⁻¹) ^ (Q + 1))
            ≤ (9 * (100 : ℝ) ^ (j - k)) ^ Q *
              (P.CR * (100 * ((100 : ℝ) ^ (j - k))⁻¹) ^ (Q + 1)) :=
              mul_le_mul_of_nonneg_right hcard' (mul_nonneg hCR (by positivity))
          _ = 9 ^ Q * P.CR * 100 ^ (Q + 1) * ((100 : ℝ) ^ (j - k))⁻¹ := by
              rw [mul_pow, mul_pow, inv_pow, pow_succ _ Q, pow_succ ((100 : ℝ) ^ (j - k)) Q]
              field_simp
      · have hfilt : (Finset.univ.filter fun v : N.Node => N.level v = j ∧ k < j ∧
            σ.coordinateDist c (N.point v) < 4 * scale k) = ∅ := by
          ext v
          simp [hkj]
        rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine (Finset.sum_le_sum hlev).trans ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hs := sum_filter_lt_inv_zpow_le (Finset.Icc N.bottom N.top) k
    have hc : (0 : ℝ) ≤ 9 ^ Q * P.CR * 100 ^ (Q + 1) :=
      mul_nonneg (mul_nonneg (by positivity) hCR) (by positivity)
    calc 9 ^ Q * P.CR * 100 ^ (Q + 1) *
          ∑ j ∈ (Finset.Icc N.bottom N.top).filter (fun j => k < j), ((100 : ℝ) ^ (j - k))⁻¹
        ≤ 9 ^ Q * P.CR * 100 ^ (Q + 1) * (1 / 99) := mul_le_mul_of_nonneg_left hs hc
      _ = 9 ^ Q * P.CR * 100 ^ (Q + 1) / 99 := by ring

end NetTree

end B0206.Forest

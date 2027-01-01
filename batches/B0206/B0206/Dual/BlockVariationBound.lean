module

public import B0206.Dual.BlockVariation

@[expose] public section

namespace B0206.Dual

open B0206 NormedForest

noncomputable section

theorem sum_range_two_pow_le (k : ℕ) : ∑ j ∈ Finset.range k, (2 : ℝ) ^ j ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem inv_two_pow_mul_rpow (r : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ (1 - 1 / r) = ((2 : ℝ) ^ (-1 / r)) ^ k := by
  rw [← Real.rpow_natCast_mul zero_le_two, mul_comm (k : ℝ), Real.rpow_mul_natCast zero_le_two,
    ← inv_pow, ← mul_pow]
  congr 1
  rw [show -1 / r = (1 - 1 / r) + (-1 : ℝ) by ring, Real.rpow_add two_pos, Real.rpow_neg_one,
    mul_comm]

variable (T : NormedForest) {n : ℕ}

theorem pair_sub_right (μ : T.DualFamily) (f g : T.Family) :
    T.pair μ (f - g) = T.pair μ f - T.pair μ g := by
  simp [NormedForest.pair, Finset.sum_sub_distrib]

theorem sum_pair_le_blockVariation_sharp (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r)
    (hGM : ∀ (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ),
      (∀ I ∈ P, S.IsAncestor I.1 I.2) →
      (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
        (D.card : ℝ) < t) →
      ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2)
    (M : Fin n → T.DualFamily) (F : Fin n → T.Family) {t : ℝ} (ht : 0 < t)
    (hB : T.tensorB (conj r) n F ≤ 1) (hA : T.tensorA (conj r) n F ≤ t) :
    ∑ i, T.pair (M i) (F i) ≤
      2 * (8 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r)) * t ^ (1 - 1 / r) *
      blockVariation T r n M := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans hr
  set q := conj r with hqdef
  have hq : 1 < q := one_lt_conj hr
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpq : q.HolderConjugate r := (holderConjugate_conj hr).symm
  have hstage : ∀ j : ℕ, ∃ N : Finset T.Node, ((N.card : ℝ) < 2 * t * 2 ^ j) ∧
      ∀ u v, T.IsAncestor u v → ((2 : ℝ) ^ j)⁻¹ < finLpNorm q (segmentDiff T F u v) →
        ∃ x ∈ N, x ∈ T.segment u v := by
    intro j
    have h2 : (0 : ℝ) < 2 ^ j := by positivity
    obtain ⟨N, hN1, hN2⟩ := hGM T.toForestShape
      (Finset.univ.filter fun I : T.Node × T.Node => T.IsAncestor I.1 I.2 ∧
        ((2 : ℝ) ^ j)⁻¹ < finLpNorm q (segmentDiff T F I.1 I.2)) (2 * t * 2 ^ j)
      (fun I hI => (Finset.mem_filter.1 hI).2.1) (fun D hDP hdisj => by
        have h := card_mul_lt_of_pairwiseDisjoint T hT hq.le F ht hA D
          (fun I hI => (Finset.mem_filter.1 (hDP hI)).2.2) hdisj
        calc (D.card : ℝ) = D.card * ((2 : ℝ) ^ j)⁻¹ * 2 ^ j := by field_simp
          _ < 2 * t * 2 ^ j := mul_lt_mul_of_pos_right h h2)
    exact ⟨N, hN1, fun u v huv hlt =>
      hN2 (u, v) (Finset.mem_filter.2 ⟨Finset.mem_univ _, huv, hlt⟩)⟩
  choose N hN1 hN2 using hstage
  set U : ℕ → Finset T.Node := fun k => (Finset.range k).biUnion N with hUdef
  have hU0 : U 0 = ∅ := by simp [hUdef]
  have hUmono : ∀ k, U k ⊆ U (k + 1) := fun k =>
    Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.range_subset_range.2 (Nat.le_succ k))
  have hUcard : ∀ k, ((U k).card : ℝ) ≤ 2 * t * 2 ^ k := by
    intro k
    calc ((U k).card : ℝ) ≤ ∑ j ∈ Finset.range k, ((N j).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range k, 2 * t * 2 ^ j := Finset.sum_le_sum fun j _ => (hN1 j).le
      _ ≤ 2 * t * 2 ^ k := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_range_two_pow_le k) (by positivity)
  have hUhit : ∀ k u v, T.IsAncestor u v →
      ((2 : ℝ) ^ k)⁻¹ < finLpNorm q (segmentDiff T F u v) → ∃ x ∈ U (k + 1), x ∈ T.segment u v :=
    fun k u v h hlt => by
      obtain ⟨x, hx, hxs⟩ := hN2 k u v h hlt
      exact ⟨x, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), hx⟩, hxs⟩
  have happrox : ∀ k v, finLpNorm q (fun i => F i v - approx T (U k) F i v) ≤
      2 * ((2 : ℝ) ^ k)⁻¹ := by
    intro k v
    cases k with
    | zero =>
      have h0 : (fun i => F i v - approx T (U 0) F i v) = fun i => F i v := by
        funext i
        rw [hU0, approx_empty]
        simp
      rw [h0]
      calc finLpNorm q (fun i => F i v) ≤ T.tensorB q n F :=
            le_ciSup (f := fun v => finLpNorm q (fun i => F i v)) (Set.finite_range _).bddAbove v
        _ ≤ 1 := hB
        _ ≤ 2 * ((2 : ℝ) ^ 0)⁻¹ := by norm_num
    | succ k =>
      calc finLpNorm q (fun i => F i v - approx T (U (k + 1)) F i v) ≤ ((2 : ℝ) ^ k)⁻¹ :=
            finLpNorm_sub_approx_le T hq0 F (U (k + 1)) (by positivity) (hUhit k) v
        _ = 2 * ((2 : ℝ) ^ (k + 1))⁻¹ := by
            rw [pow_succ]
            field_simp
  set V := blockVariation T r n M with hVdef
  have hV0 : 0 ≤ V := blockVariation_nonneg T r M
  have hstage_le : ∀ k, ∑ i, T.pair (M i) (approx T (U (k + 1)) F i - approx T (U k) F i) ≤
      2 * (8 : ℝ) ^ (1 - 1 / r) * t ^ (1 - 1 / r) * V * ((2 : ℝ) ^ (-1 / r)) ^ k := by
    intro k
    set W := U (k + 1) with hW
    set e : Fin n → T.Family := fun i => approx T W F i - approx T (U k) F i with he_def
    have he : ∀ i v, e i v = T.transfer v (blockTop T.toForestShape W v)
        (e i (blockTop T.toForestShape W v)) := by
      intro i v
      simp only [he_def, Pi.sub_apply, map_sub]
      rw [← approx_eq_transfer T (subset_refl W), ← approx_eq_transfer T (hUmono k)]
    rw [sum_pair_eq_sum_blockSum T W M e he]
    have hzero : ∀ w ∈ tops W, w ∉ W → ∑ i, blockSum T W w (M i) (e i w) = 0 := by
      intro w hw hwW
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : approx T W F i w = 0 := approx_of_not_mem T (subset_refl W) F i (mem_tops.1 hw) hwW
      have h2 : approx T (U k) F i w = 0 :=
        approx_of_not_mem T (hUmono k) F i (mem_tops.1 hw) hwW
      simp [he_def, h1, h2]
    rw [← Finset.sum_subset (subset_tops W) hzero]
    set z : T.Node → ℝ := fun w => finLpNorm r fun i => blockSum T W w (M i) with hz
    have hterm : ∀ w ∈ W, ∑ i, blockSum T W w (M i) (e i w) ≤ z w * (2 * ((2 : ℝ) ^ k)⁻¹) := by
      intro w hw
      have hew : (fun i => e i w) = fun i => F i w - approx T (U k) F i w := by
        funext i
        simp [he_def, approx_of_mem T F i hw]
      calc ∑ i, blockSum T W w (M i) (e i w) ≤ z w * finLpNorm q (fun i => e i w) :=
            sum_apply_le_holder hpq _ _
        _ ≤ z w * (2 * ((2 : ℝ) ^ k)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (finLpNorm_nonneg _ _)
            rw [hew]
            exact happrox k w
    have hd : ∑ w ∈ W, (blockWeight W w : ℝ) ≤ 8 * t * 2 ^ k := by
      calc ∑ w ∈ W, (blockWeight W w : ℝ) ≤ 2 * W.card := sum_blockWeight_le W
        _ ≤ 2 * (2 * t * 2 ^ (k + 1)) := mul_le_mul_of_nonneg_left (hUcard (k + 1)) zero_le_two
        _ = 8 * t * 2 ^ k := by rw [pow_succ]; ring
    have hsumz : ∑ w ∈ W, z w ≤ (8 * t * 2 ^ k) ^ (1 - 1 / r) * V := by
      have hzw : ∀ w, 0 ≤ z w / blockWeight W w :=
        fun w => div_nonneg (finLpNorm_nonneg _ _) (Nat.cast_nonneg _)
      calc ∑ w ∈ W, z w = ∑ w ∈ W, (blockWeight W w : ℝ) * (z w / blockWeight W w) :=
            Finset.sum_congr rfl fun w _ => (mul_div_cancel₀ _ (blockWeight_pos W w).ne').symm
        _ ≤ (∑ w ∈ W, (blockWeight W w : ℝ)) ^ (1 - r⁻¹) *
              (∑ w ∈ W, (blockWeight W w : ℝ) * (z w / blockWeight W w) ^ r) ^ r⁻¹ :=
            Real.inner_le_weight_mul_Lp_of_nonneg W hr.le _ _ (fun w => Nat.cast_nonneg _) hzw
        _ ≤ (8 * t * 2 ^ k) ^ (1 - 1 / r) * V := by
            rw [← one_div]
            refine mul_le_mul (Real.rpow_le_rpow
              (Finset.sum_nonneg fun w _ => Nat.cast_nonneg _) hd
              (sub_nonneg.2 ((div_le_one hr0).2 hr.le))) ?_
              (Real.rpow_nonneg (Finset.sum_nonneg fun w _ =>
                mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hzw w) _)) _)
              (Real.rpow_nonneg (by positivity) _)
            refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun w _ =>
              mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hzw w) _)) ?_
              (one_div_nonneg.2 hr0.le)) (le_blockVariation T r M W)
            exact Finset.sum_le_sum_of_subset_of_nonneg (subset_tops W) fun w _ _ =>
              mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (hzw w) _)
    calc ∑ w ∈ W, ∑ i, blockSum T W w (M i) (e i w)
        ≤ ∑ w ∈ W, z w * (2 * ((2 : ℝ) ^ k)⁻¹) := Finset.sum_le_sum hterm
      _ = 2 * ((2 : ℝ) ^ k)⁻¹ * ∑ w ∈ W, z w := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ 2 * ((2 : ℝ) ^ k)⁻¹ * ((8 * t * 2 ^ k) ^ (1 - 1 / r) * V) :=
          mul_le_mul_of_nonneg_left hsumz (by positivity)
      _ = 2 * (8 : ℝ) ^ (1 - 1 / r) * t ^ (1 - 1 / r) * V *
            (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k) ^ (1 - 1 / r)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) ht.le]
          ring
      _ = 2 * (8 : ℝ) ^ (1 - 1 / r) * t ^ (1 - 1 / r) * V * ((2 : ℝ) ^ (-1 / r)) ^ k := by
          rw [inv_two_pow_mul_rpow]
  have htel : ∀ K, ∑ i, T.pair (M i) (F i) =
      ∑ i, T.pair (M i) (F i - approx T (U K) F i) +
        ∑ k ∈ Finset.range K,
          ∑ i, T.pair (M i) (approx T (U (k + 1)) F i - approx T (U k) F i) := by
    intro K
    have h1 : ∀ k, ∑ i, T.pair (M i) (approx T (U (k + 1)) F i - approx T (U k) F i) =
        ∑ i, T.pair (M i) (approx T (U (k + 1)) F i) - ∑ i, T.pair (M i) (approx T (U k) F i) :=
      fun k => by simp_rw [pair_sub_right, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun k _ => h1 k,
      Finset.sum_range_sub (fun k => ∑ i, T.pair (M i) (approx T (U k) F i)), hU0, approx_empty]
    have hg0 : ∑ i, T.pair (M i) ((0 : Fin n → T.Family) i) = 0 := by
      simp [NormedForest.pair]
    simp_rw [pair_sub_right, Finset.sum_sub_distrib]
    rw [hg0]
    ring
  set C0 := ∑ i, ∑ v, ‖M i v‖ with hC0
  have hC0nn : 0 ≤ C0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun v _ => norm_nonneg _
  have hrem : ∀ K, ∑ i, T.pair (M i) (F i - approx T (U K) F i) ≤
      C0 * (2 * ((2 : ℝ) ^ K)⁻¹) := by
    intro K
    rw [hC0, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold NormedForest.pair
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    calc M i v ((F i - approx T (U K) F i) v) ≤ ‖M i v‖ * ‖F i v - approx T (U K) F i v‖ :=
          (Real.le_norm_self _).trans ((M i v).le_opNorm _)
      _ ≤ ‖M i v‖ * (2 * ((2 : ℝ) ^ K)⁻¹) := mul_le_mul_of_nonneg_left
          ((norm_le_finLpNorm hq0 (fun i => F i v - approx T (U K) F i v) i).trans
            (happrox K v)) (norm_nonneg _)
  set ρ := (2 : ℝ) ^ (-1 / r) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos two_pos _
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by norm_num) hr0)
  have hgeom : ∀ K, ∑ k ∈ Finset.range K, ρ ^ k ≤ (1 - ρ)⁻¹ := by
    intro K
    rw [geom_sum_eq hρ1.ne K, ← neg_div_neg_eq, neg_sub, neg_sub,
      div_le_iff₀ (by linarith), inv_mul_cancel₀ (by linarith)]
    linarith [pow_nonneg hρ0.le K]
  set Cst := 2 * (8 : ℝ) ^ (1 - 1 / r) * t ^ (1 - 1 / r) * V with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  have hcirc : Cst * (1 - ρ)⁻¹ =
      2 * (8 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r)) * t ^ (1 - 1 / r) * V := by
    rw [hCst, hρ]
    field_simp
  have hfinal : ∀ K, ∑ i, T.pair (M i) (F i) ≤
      C0 * (2 * ((2 : ℝ) ^ K)⁻¹) +
        2 * (8 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r)) * t ^ (1 - 1 / r) * V := by
    intro K
    rw [htel K]
    refine add_le_add (hrem K) ?_
    calc ∑ k ∈ Finset.range K,
          ∑ i, T.pair (M i) (approx T (U (k + 1)) F i - approx T (U k) F i)
        ≤ ∑ k ∈ Finset.range K, Cst * ρ ^ k := Finset.sum_le_sum fun k _ => hstage_le k
      _ = Cst * ∑ k ∈ Finset.range K, ρ ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ Cst * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left (hgeom K) hCst0
      _ = 2 * (8 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r)) * t ^ (1 - 1 / r) * V := hcirc
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < 2 * C0 + 1))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hKb : C0 * (2 * ((2 : ℝ) ^ K)⁻¹) < ε := by
    have h1 : C0 * (2 * ((2 : ℝ) ^ K)⁻¹) ≤ (2 * C0 + 1) * (1 / 2) ^ K := by
      rw [one_div, inv_pow]
      have : 0 ≤ ((2 : ℝ) ^ K)⁻¹ := by positivity
      nlinarith
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C0 + 1)).1 hK
    linarith
  linarith [hfinal K]

theorem sharp_constant_le_cCirc {r : ℝ} (hr : 1 < r) :
    2 * (8 : ℝ) ^ (1 - 1 / r) / (1 - (2 : ℝ) ^ (-1 / r)) ≤ cCirc r := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hρ1 : (2 : ℝ) ^ (-1 / r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (div_neg_of_neg_of_pos (by norm_num) hr0)
  unfold cCirc
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) (by linarith)
  exact Real.rpow_le_rpow (by norm_num) (by norm_num) (sub_nonneg.2 ((div_le_one hr0).2 hr.le))

theorem sum_pair_le_blockVariation (hT : T.TransferLE 2) {r : ℝ} (hr : 1 < r)
    (hGM : ∀ (S : ForestShape) (P : Finset (S.Node × S.Node)) (t : ℝ),
      (∀ I ∈ P, S.IsAncestor I.1 I.2) →
      (∀ D ⊆ P, (D : Set (S.Node × S.Node)).PairwiseDisjoint (fun I => S.segment I.1 I.2) →
        (D.card : ℝ) < t) →
      ∃ M : Finset S.Node, (M.card : ℝ) < t ∧ ∀ I ∈ P, ∃ w ∈ M, w ∈ S.segment I.1 I.2)
    (M : Fin n → T.DualFamily) (F : Fin n → T.Family) {t : ℝ} (ht : 0 < t)
    (hB : T.tensorB (conj r) n F ≤ 1) (hA : T.tensorA (conj r) n F ≤ t) :
    ∑ i, T.pair (M i) (F i) ≤ cCirc r * t ^ (1 - 1 / r) * blockVariation T r n M :=
  (sum_pair_le_blockVariation_sharp T hT hr hGM M F ht hB hA).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sharp_constant_le_cCirc hr)
      (Real.rpow_nonneg ht.le _)) (blockVariation_nonneg T r M))

end

end B0206.Dual

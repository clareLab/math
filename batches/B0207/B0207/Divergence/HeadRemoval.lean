module

public import B0207.Averaging.Equivariant
public import B0207.Lifts.Horizontal
public import B0207.Divergence.Rescale
public import B0207.Block.TwoSided
public import B0207.Main.Reflexive

@[expose] public section

namespace B0207

noncomputable section

open Filter Topology Statements
open scoped RealInnerProductSpace ENNReal

namespace EquivariantMapData

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (D : EquivariantMapData Y Y)

theorem increment_eq_smul (hR : ∀ y, D.R y = y) {g : ℝ × ℝ × ℝ} (hg : g ∈ dyadicPoints)
    (i : Fin 2) {t : ℝ} (ht : t ∈ dyadicRationals) :
    D.increment g i t = t • D.increment 0 i 1 := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hg' : heisenbergMul g (horizontalStep i t) ∈ dyadicPoints :=
      heisenbergMul_mem_dyadicPoints hg (horizontalStep_mem_dyadicPoints i ht)
    have hpos := D.R_increment hg' i (neg_mem_dyadicRationals ht) (neg_pos.mpr h)
    rw [hR, hR] at hpos
    have hback : heisenbergMul (heisenbergMul g (horizontalStep i t)) (horizontalStep i (-t)) =
        g := by
      rw [heisenbergMul_assoc, ← horizontalStep_add, add_neg_cancel, horizontalStep_zero,
        heisenbergMul_zero]
    have hneg : D.increment g i t = -D.increment (heisenbergMul g (horizontalStep i t)) i (-t) := by
      simp only [increment, hback, neg_sub]
    rw [hneg, hpos, neg_smul, neg_neg]
  · simp [increment, horizontalStep_zero]
  · have := D.R_increment hg i ht h
    rwa [hR, hR] at this

theorem map_central (hR : ∀ y, D.R y = y) {x : ℝ × ℝ × ℝ} (hx : x ∈ dyadicPoints) {w : ℝ}
    (hw : w ∈ dyadicRationals) : D.b (heisenbergMul x (centralElement w)) = D.b x := by
  have hc := commutator_horizontalStep 1 w
  rw [one_mul] at hc
  have h1 : heisenbergMul x (horizontalStep 0 1) ∈ dyadicPoints :=
    heisenbergMul_mem_dyadicPoints hx (horizontalStep_mem_dyadicPoints 0 one_mem_dyadicRationals)
  have h2 : heisenbergMul (heisenbergMul x (horizontalStep 0 1)) (horizontalStep 1 w) ∈
      dyadicPoints := heisenbergMul_mem_dyadicPoints h1 (horizontalStep_mem_dyadicPoints 1 hw)
  have h3 : heisenbergMul (heisenbergMul (heisenbergMul x (horizontalStep 0 1))
      (horizontalStep 1 w)) (horizontalStep 0 (-1)) ∈ dyadicPoints :=
    heisenbergMul_mem_dyadicPoints h2
      (horizontalStep_mem_dyadicPoints 0 (neg_mem_dyadicRationals one_mem_dyadicRationals))
  have key : D.b (heisenbergMul x (centralElement w)) - D.b x =
      D.increment (heisenbergMul (heisenbergMul (heisenbergMul x (horizontalStep 0 1))
        (horizontalStep 1 w)) (horizontalStep 0 (-1))) 1 (-w) +
      D.increment (heisenbergMul (heisenbergMul x (horizontalStep 0 1))
        (horizontalStep 1 w)) 0 (-1) +
      D.increment (heisenbergMul x (horizontalStep 0 1)) 1 w + D.increment x 0 1 := by
    rw [← hc]
    simp only [increment, heisenbergMul_assoc]
    abel
  rw [D.increment_eq_smul hR h3 1 (neg_mem_dyadicRationals hw),
    D.increment_eq_smul hR h2 0 (neg_mem_dyadicRationals one_mem_dyadicRationals),
    D.increment_eq_smul hR h1 1 hw, D.increment_eq_smul hR hx 0 one_mem_dyadicRationals] at key
  refine sub_eq_zero.mp (key.trans ?_)
  simp only [neg_smul, one_smul]
  abel

end EquivariantMapData

variable {Nk : ℕ → ℕ} {Dk : ℕ → ℝ}

abbrev HeadSpace (Nk : ℕ → ℕ) (n : ℕ) : Type := PiLp 2 fun k : Fin n => BlockHilbert (Nk k)

def blockEntry (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) (x : lp (blockSequence Nk Dk).E 2) (k : ℕ) :
    BlockSpace (Nk k) (Dk k) :=
  ((show blockSubspace Nk Dk k from x k) : BlockSpace (Nk k) (Dk k))

theorem norm_blockEntry (x : lp (blockSequence Nk Dk).E 2) (k : ℕ) :
    ‖blockEntry Nk Dk x k‖ = ‖x k‖ := rfl

theorem blockEntry_sub (x y : lp (blockSequence Nk Dk).E 2) (k : ℕ) :
    blockEntry Nk Dk (x - y) k = blockEntry Nk Dk x k - blockEntry Nk Dk y k := rfl

def headPart (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) (n : ℕ) (x : lp (blockSequence Nk Dk).E 2) :
    HeadSpace Nk n :=
  WithLp.toLp 2 fun k => (toBlockSpace (Nk k) (Dk k)).symm (blockEntry Nk Dk x k)

theorem headPart_sub (n : ℕ) (x y : lp (blockSequence Nk Dk).E 2) :
    headPart Nk Dk n x - headPart Nk Dk n y = headPart Nk Dk n (x - y) := by
  simp only [headPart, blockEntry_sub, map_sub]
  rfl

def headConstant (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, blockNormConstant (Nk k) (Dk k)

theorem headConstant_nonneg (n : ℕ) : 0 ≤ headConstant Nk Dk n :=
  Finset.sum_nonneg fun _ _ => (zero_le_one.trans (one_le_blockNormConstant _ _))

theorem norm_headPart_le (n : ℕ) (x : lp (blockSequence Nk Dk).E 2) :
    ‖headPart Nk Dk n x‖ ≤ headConstant Nk Dk n * ‖x‖ := by
  have hC := headConstant_nonneg (Nk := Nk) (Dk := Dk) n
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hk : ∀ k : Fin n, ‖(headPart Nk Dk n x) k‖ ^ 2 ≤
      headConstant Nk Dk n ^ 2 * ‖x k‖ ^ 2 := by
    intro k
    have h1 := norm_le_blockNorm (Nk k) (Dk k) ((toBlockSpace (Nk k) (Dk k)).symm
      (blockEntry Nk Dk x k))
    have h2 : blockNorm (Nk k) (Dk k) ((toBlockSpace (Nk k) (Dk k)).symm
        (blockEntry Nk Dk x k)) = ‖x k‖ := rfl
    have h3 : blockNormConstant (Nk k) (Dk k) ≤ headConstant Nk Dk n :=
      Finset.single_le_sum (f := fun k => blockNormConstant (Nk k) (Dk k))
        (fun k _ => zero_le_one.trans (one_le_blockNormConstant _ _))
        (Finset.mem_range.mpr k.2)
    rw [h2] at h1
    have h4 : ‖(headPart Nk Dk n x) k‖ ≤ headConstant Nk Dk n * ‖x k‖ :=
      h1.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have := pow_le_pow_left₀ (norm_nonneg _) h4 2
    rwa [mul_pow] at this
  calc ∑ k : Fin n, ‖(headPart Nk Dk n x) k‖ ^ 2 ≤
      ∑ k : Fin n, headConstant Nk Dk n ^ 2 * ‖x k‖ ^ 2 := Finset.sum_le_sum fun k _ => hk k
    _ = headConstant Nk Dk n ^ 2 * ∑ k ∈ Finset.range n, ‖x k‖ ^ 2 := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => ‖x k‖ ^ 2) n]
    _ ≤ headConstant Nk Dk n ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (lp_two_sum_sq_le x _) (by positivity)
    _ = (headConstant Nk Dk n * ‖x‖) ^ 2 := by ring

theorem sum_sq_le_norm_headPart (n : ℕ) (x : lp (blockSequence Nk Dk).E 2) :
    ∑ k ∈ Finset.range n, ‖x k‖ ^ 2 ≤ ‖headPart Nk Dk n x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range (fun k => ‖x k‖ ^ 2) n]
  refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact blockNorm_le_norm (Nk k) (Dk k) _

abbrev TailSpace (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) (n r : ℕ) : Type :=
  PiLp 2 fun j : Fin r => BlockSpace (Nk (n + j)) (Dk (n + j))

def tailPart (Nk : ℕ → ℕ) (Dk : ℕ → ℝ) (n r : ℕ) (x : lp (blockSequence Nk Dk).E 2) :
    TailSpace Nk Dk n r :=
  WithLp.toLp 2 fun j => blockEntry Nk Dk x (n + j)

theorem tailPart_sub (n r : ℕ) (x y : lp (blockSequence Nk Dk).E 2) :
    tailPart Nk Dk n r x - tailPart Nk Dk n r y = tailPart Nk Dk n r (x - y) := rfl

theorem norm_tailPart_sq (n r : ℕ) (x : lp (blockSequence Nk Dk).E 2) :
    ‖tailPart Nk Dk n r x‖ ^ 2 =
      ∑ k ∈ Finset.range (n + r), ‖x k‖ ^ 2 - ∑ k ∈ Finset.range n, ‖x k‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_range_add, add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range (fun j => ‖x (n + j)‖ ^ 2) r]
  rfl

theorem eventually_sum_sq_ge (x : lp (blockSequence Nk Dk).E 2) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ‖x‖ ^ 2 - δ ≤ ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 := by
  have h := (lp.hasSum_norm (p := 2) (by simp) x).tendsto_sum_nat
  simp only [lp_two_toReal] at h
  have h' : ∀ᶠ N in atTop, ‖x‖ ^ (2 : ℝ) - δ < ∑ k ∈ Finset.range N, ‖x k‖ ^ (2 : ℝ) :=
    h.eventually (lt_mem_nhds (by linarith))
  filter_upwards [h'] with N hN
  have e : ∀ a : ℝ, a ^ (2 : ℝ) = a ^ 2 := fun a => Real.rpow_two a
  simp only [e] at hN
  exact hN.le

theorem exists_tail_map {L₀ : ℝ} (hL₀ : 1 ≤ L₀)
    (hX : ∀ N, BallEmbedsWith (lp (blockSequence Nk Dk).E 2) N L₀) (n : ℕ)
    (K : Finset (ℝ × ℝ × ℝ)) (hK : ∀ g ∈ K, g ∈ dyadicPoints) :
    ∃ r : ℕ, ∃ f : ℝ × ℝ × ℝ → TailSpace Nk Dk n r, ∀ x ∈ K, ∀ y ∈ K,
      ‖f x - f y‖ ≤ heisenbergDist x y ∧
        (x.1 = y.1 → x.2.1 = y.2.1 → heisenbergDist x y ≤ 24 * L₀ * ‖f x - f y‖) := by
  classical
  obtain ⟨e, he⟩ := dyadicPoints_countable.exists_eq_range ⟨0, zero_mem_dyadicPoints⟩
  set Kx : ℕ → Finset (ℝ × ℝ × ℝ) := fun m => insert 0 (K ∪ (Finset.range m).image e)
  have hKx : ∀ m, ∀ g ∈ Kx m, g ∈ dyadicPoints := by
    intro m g hg
    simp only [Kx, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hg
    rcases hg with rfl | hg | ⟨j, -, rfl⟩
    · exact zero_mem_dyadicPoints
    · exact hK g hg
    · rw [he]
      exact Set.mem_range_self j
  set K2 : ℕ → Finset (ℝ × ℝ × ℝ) := fun m =>
    (foelnerSet m).biUnion fun u => (Kx m).image (similarityAct u)
  have hK2 : ∀ m, ∀ g ∈ K2 m, g ∈ dyadicPoints := by
    intro m g hg
    simp only [K2, Finset.mem_biUnion, Finset.mem_image] at hg
    obtain ⟨u, hu, x, hx, rfl⟩ := hg
    exact similarityAct_mem_dyadicPoints (mem_foelnerSet_dyadic hu).1 (hKx m x hx)
  have hmemK2 : ∀ m, ∀ u ∈ foelnerSet m, ∀ g ∈ Kx m, similarityAct u g ∈ K2 m := by
    intro m u hu g hg
    simp only [K2, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨u, hu, g, hg, rfl⟩
  choose F hF using fun m => exists_map_of_ballEmbedsWith hL₀ hX (K2 m) (hK2 m)
  set A : AveragingData (fun _ => Fin n) (fun _ k => BlockHilbert (Nk k)) :=
    { f := fun m g => headPart Nk Dk n (F m g)
      K := Kx
      L := headConstant Nk Dk n
      L_nonneg := headConstant_nonneg n
      zero_mem := fun m => Finset.mem_insert_self _ _
      exhaust := by
        intro g hg
        rw [he] at hg
        obtain ⟨j, rfl⟩ := hg
        filter_upwards [eventually_gt_atTop j] with m hm
        simp only [Kx, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
        exact Or.inr (Or.inr ⟨j, Finset.mem_range.mpr hm, rfl⟩)
      lipschitz := by
        intro m u hu g hg h hh
        rw [headPart_sub]
        refine (norm_headPart_le n _).trans ?_
        exact mul_le_mul_of_nonneg_left
          (hF m _ (hmemK2 m u hu g hg) _ (hmemK2 m u hu h hh)).2 (headConstant_nonneg n) }
  set D : EquivariantMapData
      (Ultraproduct (AveragedSpace (J := fun _ => Fin n) fun _ k => BlockHilbert (Nk k))
        hyperfilterNat)
      (Ultraproduct (AveragedSpace (J := fun _ => Fin n) fun _ k => BlockHilbert (Nk k))
        hyperfilterNat) :=
    { b := A.map
      R := id
      T := AveragingData.transport _
      T' := AveragingData.transport _
      L := A.L
      lipschitz := fun g hg h hh => A.norm_map_sub_le hg hh
      equivariant := fun σ hσ g hg h hh => A.map_equivariant hσ hg hh
      norm_T := fun σ y => norm_ultraMap _ y
      norm_R := fun y => rfl
      R_add := fun y y' _ => rfl
      R_smul := fun c _ y => rfl
      R_T := fun σ y => rfl
      T'_smul := fun σ c p => ultraMap_smul _ c p
      norm_T'_sub := fun σ p q => by
        simp only [AveragingData.transport]
        rw [← ultraMap_sub, norm_ultraMap]
      R_continuous := continuous_id }
  have hcollapse : ∀ x ∈ K, ∀ y ∈ K, x.1 = y.1 → x.2.1 = y.2.1 → A.map y = A.map x := by
    intro x hx y hy h1 h2
    have hxd := hK x hx
    have hyd := hK y hy
    have hw : y.2.2 - x.2.2 ∈ dyadicRationals :=
      sub_mem_dyadicRationals hyd.2.2 hxd.2.2
    have hy' : y = heisenbergMul x (centralElement (y.2.2 - x.2.2)) := by
      rw [heisenbergMul_centralElement]
      ext <;> simp [h1, h2]
    have := D.map_central (fun _ => rfl) hxd hw
    rw [← hy'] at this
    exact this
  set pairs := (K ×ˢ K).filter fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
    p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.1 ∧ p.1 ≠ p.2
  have hdpos : ∀ p ∈ pairs, 0 < heisenbergDist p.1 p.2 := by
    intro p hp
    simp only [pairs, Finset.mem_filter] at hp
    refine lt_of_le_of_ne (heisenbergDist_nonneg _ _) fun h0 => hp.2.2.2 ?_
    exact heisenbergDist_eq_zero h0.symm
  set ε : ℝ := 1 / (576 * L₀ ^ 2)
  have hε : 0 < ε := by positivity
  have hlim : Tendsto (fun m => ∑ p ∈ pairs, ‖A.averaged m p.2 - A.averaged m p.1‖ ^ 2 /
      heisenbergDist p.1 p.2 ^ 2) (hyperfilterNat : Filter ℕ) (𝓝 0) := by
    have : (0 : ℝ) = ∑ p ∈ pairs, (0 : ℝ) ^ 2 / heisenbergDist p.1 p.2 ^ 2 := by simp
    rw [this]
    refine tendsto_finsetSum _ fun p hp => ?_
    have hp' := hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp'
    have hc := hcollapse p.1 hp'.1.1 p.2 hp'.1.2 hp'.2.1 hp'.2.2.1
    have ht := tendsto_norm_sub_of_ultraOf_eq _ _ hc
    exact (ht.pow 2).div_const _
  obtain ⟨m, hm, hm1⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (eventually_hyperfilterNat (eventually_ge_atTop 1))).exists
  have hcard : (0 : ℝ) < (foelnerSet m).card := by
    have : 0 < (foelnerSet m).card := by
      rw [card_foelnerSet]
      refine Nat.mul_pos (Finset.card_pos.mpr ⟨0, ?_⟩) (by omega)
      simp [foelnerBox]
    exact_mod_cast this
  have hKm : ∀ x ∈ K, x ∈ Kx m := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  set S : foelnerSet m → ℝ := fun u => ∑ p ∈ pairs,
    ((2 : ℝ) ^ (u : Similarity).2)⁻¹ ^ 2 * ‖headPart Nk Dk n (F m (similarityAct u p.2) -
      F m (similarityAct u p.1))‖ ^ 2 / heisenbergDist p.1 p.2 ^ 2
  have hsumS : ∑ u, ((foelnerSet m).card : ℝ)⁻¹ * S u < ∑ _u : foelnerSet m,
      ((foelnerSet m).card : ℝ)⁻¹ * ε := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hcard.ne', one_mul, ← Finset.mul_sum]
    refine lt_of_eq_of_lt ?_ hm
    simp only [S]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product] at hp'
    rw [A.averaged_of_mem (hKm _ hp'.1.2), A.averaged_of_mem (hKm _ hp'.1.1),
      ← flattenRows_sub, norm_flattenRows_sq, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Pi.sub_apply, AveragingData.row_sub_row, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (AveragingData.rowScale_nonneg m u), AveragingData.rowScale]
    simp only [A, headPart_sub]
    rw [mul_pow, mul_pow, inv_pow (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  obtain ⟨u, -, hu⟩ := Finset.exists_lt_of_sum_lt hsumS
  have hSu : S u < ε := lt_of_mul_lt_mul_left hu (inv_nonneg.mpr hcard.le)
  have hr2 : (0 : ℝ) < 2 ^ (u : Similarity).2 := zpow_pos two_pos _
  have hhead : ∀ p ∈ pairs, ‖headPart Nk Dk n (F m (similarityAct u p.2) -
      F m (similarityAct u p.1))‖ ^ 2 ≤ ε * (2 ^ (u : Similarity).2 *
        heisenbergDist p.1 p.2) ^ 2 := by
    intro p hp
    have hle := Finset.single_le_sum (f := fun p => ((2 : ℝ) ^ (u : Similarity).2)⁻¹ ^ 2 *
      ‖headPart Nk Dk n (F m (similarityAct u p.2) - F m (similarityAct u p.1))‖ ^ 2 /
        heisenbergDist p.1 p.2 ^ 2) (fun p _ => by positivity) hp
    have h1 : ((2 : ℝ) ^ (u : Similarity).2)⁻¹ ^ 2 * ‖headPart Nk Dk n
        (F m (similarityAct u p.2) - F m (similarityAct u p.1))‖ ^ 2 /
          heisenbergDist p.1 p.2 ^ 2 < ε := lt_of_le_of_lt hle hSu
    have hd := hdpos p hp
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : ‖headPart Nk Dk n (F m (similarityAct u p.2) - F m (similarityAct u p.1))‖ ^ 2 <
        ε * heisenbergDist p.1 p.2 ^ 2 * (2 ^ (u : Similarity).2) ^ 2 := by
      have := mul_lt_mul_of_pos_right h1 (pow_pos hr2 2)
      rwa [inv_pow, mul_comm, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
    linarith [show ε * heisenbergDist p.1 p.2 ^ 2 * (2 ^ (u : Similarity).2) ^ 2 =
      ε * (2 ^ (u : Similarity).2 * heisenbergDist p.1 p.2) ^ 2 by ring]
  have htail : ∀ᶠ N in atTop, ∀ p ∈ pairs, ‖F m (similarityAct u p.2) -
      F m (similarityAct u p.1)‖ ^ 2 - ε * (2 ^ (u : Similarity).2 * heisenbergDist p.1 p.2) ^ 2 ≤
        ∑ k ∈ Finset.range N, ‖(F m (similarityAct u p.2) - F m (similarityAct u p.1)) k‖ ^ 2 := by
    rw [Filter.eventually_all_finset]
    intro p hp
    have hd := hdpos p hp
    exact eventually_sum_sq_ge _ (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp htail
  refine ⟨N₀, fun x => ((2 : ℝ) ^ (u : Similarity).2)⁻¹ •
    tailPart Nk Dk n N₀ (F m (similarityAct u x)), fun x hx y hy => ?_⟩
  have hxK2 := hmemK2 m u u.2 x (hKm x hx)
  have hyK2 := hmemK2 m u u.2 y (hKm y hy)
  obtain ⟨hlow, hup⟩ := hF m _ hxK2 _ hyK2
  rw [heisenbergDist_similarityAct] at hlow hup
  have hfx : ((2 : ℝ) ^ (u : Similarity).2)⁻¹ • tailPart Nk Dk n N₀ (F m (similarityAct u x)) -
      ((2 : ℝ) ^ (u : Similarity).2)⁻¹ • tailPart Nk Dk n N₀ (F m (similarityAct u y)) =
        ((2 : ℝ) ^ (u : Similarity).2)⁻¹ •
          tailPart Nk Dk n N₀ (F m (similarityAct u x) - F m (similarityAct u y)) := by
    rw [← smul_sub, tailPart_sub]
  rw [hfx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr2)]
  set Δ := F m (similarityAct u x) - F m (similarityAct u y)
  have hT := norm_tailPart_sq n N₀ Δ
  have hsum1 := lp_two_sum_sq_le Δ (Finset.range (n + N₀))
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, ‖Δ k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd0 := heisenbergDist_nonneg x y
  constructor
  · have hTle : ‖tailPart Nk Dk n N₀ Δ‖ ≤ 2 ^ (u : Similarity).2 * heisenbergDist x y := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have := pow_le_pow_left₀ (norm_nonneg _) hup 2
      linarith
    rw [inv_mul_le_iff₀ hr2]
    exact hTle
  · intro h1 h2
    by_cases hxy : x = y
    · rw [hxy, heisenbergDist_self]
      positivity
    have hp : (y, x) ∈ pairs := by
      simp only [pairs, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hy, hx⟩, h1.symm, h2.symm, Ne.symm hxy⟩
    have hdyx : heisenbergDist y x = heisenbergDist x y := heisenbergDist_comm y x
    have hH : ‖headPart Nk Dk n Δ‖ ^ 2 ≤
        ε * (2 ^ (u : Similarity).2 * heisenbergDist x y) ^ 2 := by
      have := hhead (y, x) hp
      simp only at this
      rw [hdyx] at this
      exact this
    have hN : ‖Δ‖ ^ 2 - ε * (2 ^ (u : Similarity).2 * heisenbergDist x y) ^ 2 ≤
        ∑ k ∈ Finset.range (n + N₀), ‖Δ k‖ ^ 2 := by
      have := hN₀ (n + N₀) (by omega) (y, x) hp
      simp only at this
      rw [hdyx] at this
      exact this
    have hheadle := sum_sq_le_norm_headPart n Δ
    have hΔ : ‖Δ‖ ≥ 2 ^ (u : Similarity).2 * heisenbergDist x y / (12 * L₀) := by
      rw [ge_iff_le, div_le_iff₀ (by positivity)]
      linarith
    set a := 2 ^ (u : Similarity).2 * heisenbergDist x y
    have ha : 0 ≤ a := by positivity
    have hΔ2 : a ^ 2 / (144 * L₀ ^ 2) ≤ ‖Δ‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hΔ 2
      rw [div_pow] at this
      convert this using 2
      ring
    have hmid : a ^ 2 / (576 * L₀ ^ 2) ≤ ‖tailPart Nk Dk n N₀ Δ‖ ^ 2 := by
      rw [hT]
      have hL : 0 < L₀ := lt_of_lt_of_le one_pos hL₀
      have e1 : a ^ 2 / (144 * L₀ ^ 2) = 4 * (a ^ 2 / (576 * L₀ ^ 2)) := by
        field_simp
        ring
      have e2 : ε * a ^ 2 = a ^ 2 / (576 * L₀ ^ 2) := by
        simp only [ε]
        field_simp
      linarith
    have hmid' : a / (24 * L₀) ≤ ‖tailPart Nk Dk n N₀ Δ‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      rw [div_pow]
      convert hmid using 2
      ring
    have hL : 0 < L₀ := lt_of_lt_of_le one_pos hL₀
    rw [div_le_iff₀ (by positivity)] at hmid'
    calc heisenbergDist x y = (2 ^ (u : Similarity).2)⁻¹ * a := by
          simp only [a]
          field_simp
      _ ≤ (2 ^ (u : Similarity).2)⁻¹ * (‖tailPart Nk Dk n N₀ Δ‖ * (24 * L₀)) :=
          mul_le_mul_of_nonneg_left hmid' (by positivity)
      _ = 24 * L₀ * ((2 ^ (u : Similarity).2)⁻¹ * ‖tailPart Nk Dk n N₀ Δ‖) := by ring

end

end B0207

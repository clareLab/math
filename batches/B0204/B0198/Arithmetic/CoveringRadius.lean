module

public import B0198.Arithmetic.LatticeCells

public section

namespace B0198.Arithmetic

open MeasureTheory Metric Set
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

omit [IsZLattice ℝ L] in
theorem lattice_nearest (x : E) :
    ∃ z : L, ∀ w : L, ‖x - z.val‖ ≤ ‖x - w.val‖ := by
  have hc : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
  obtain ⟨y, hy, he⟩ := hc.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ x
  exact ⟨⟨y, hy⟩, fun w => by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact he.ge.trans (infDist_le_dist_of_mem w.property)⟩

omit [DiscreteTopology L] [IsZLattice ℝ L] [FiniteDimensional ℝ E] in
theorem nearest_segment {x : E} (hx : ∀ w : L, ‖x‖ ≤ ‖x - w.val‖)
    {t : ℝ} (ht : |t| ≤ 1) (w : L) : ‖t • x‖ ≤ ‖t • x - w.val‖ := by
  have h (s : ℝ) (hs : 0 ≤ s) (hu : s ≤ 1) (z : L) :
      ‖s • x‖ ≤ ‖s • x - z.val‖ := by
    have e : x - z.val = (1 - s) • x + (s • x - z.val) := by
      rw [sub_smul, one_smul]; abel
    have he := (hx z).trans (e ▸ norm_add_le ((1 - s) • x) (s • x - z.val))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)] at he
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    linarith
  rcases le_total 0 t with hp | hp
  · exact h t hp (le_trans (le_abs_self _) ht) w
  simpa only [neg_smul, Submodule.coe_neg, neg_sub_neg, norm_neg, norm_sub_rev w.val]
    using h (-t) (neg_nonneg.mpr hp) ((neg_le_abs _).trans ht) (-w)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem packing_bound {n : ℕ} (f : Fin n → E)
    (h : ∀ i j, ∀ w : L, ‖f i - f j - w.val‖ < 1 → i = j ∧ w = 0) :
    n * μ.real (ball (0 : E) (1/2)) ≤ ZLattice.covolume L μ := by
  let B i := ball (f i) (1/2)
  have he {i j : Fin n} {x y : E} (hx : x ∈ B i) (hy : y ∈ B j)
      (w : L) (hw : x - y = w.val) : i = j ∧ w = 0 := by
    apply h
    rw [← hw, show f i - f j - (x - y) = (f i - x) + (y - f j) by abel]
    rw [show (1 : ℝ) = 1/2 + 1/2 by norm_num]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_sub_rev (f i), ← dist_eq_norm, ← dist_eq_norm]
    exact add_lt_add hx hy
  have hd : Pairwise (fun i j => Disjoint (B i) (B j)) :=
    fun i j hij => disjoint_left.mpr fun x hx hy => hij (he hx hy 0 (sub_self x)).1
  have hb (i) : μ.real (B i) = μ.real (ball (0 : E) (1/2)) := by
    unfold B
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  have hm (i) : MeasurableSet (B i) := measurableSet_ball
  have hf (i) : μ (B i) ≠ ⊤ := measure_ball_lt_top.ne
  have hv := measureReal_iUnion_fintype hd hm hf
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  rw [← hv, ZLattice.covolume_eq_measure_fundamentalDomain L μ
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ)]
  apply ENNReal.toReal_mono (latticeCell_bounded L).measure_lt_top.ne
  by_contra! hlt
  have : VAddInvariantMeasure L E μ := inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E μ)
  obtain ⟨x, hx, y, hy, w, hw, hxy⟩ :=
    (ZLattice.isAddFundamentalDomain (Module.Free.chooseBasis ℤ L) μ).exists_ne_zero_vadd_eq
      (MeasurableSet.iUnion hm).nullMeasurableSet hlt
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  exact hw (he hj hi w (sub_eq_iff_eq_add.mpr hxy.symm)).2

theorem lattice_covering (hL : ∀ w : L, ‖w.val‖ < 1 → w = 0) (x : E) :
    ∃ z : L, ‖x - z.val‖ * μ.real (ball (0 : E) (1/2)) ≤ ZLattice.covolume L μ := by
  obtain ⟨z, hz⟩ := lattice_nearest L x
  let y := x - z.val
  have hy (w : L) : ‖y‖ ≤ ‖y - w.val‖ := by
    unfold y
    rw [sub_sub]
    exact hz (z + w)
  let n := ⌊‖y‖⌋₊ + 1
  let f (i : Fin n) := (i.val / ‖y‖ : ℝ) • y
  have hi (i : Fin n) : (i.val : ℝ) ≤ ‖y‖ :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (norm_nonneg y))
  refine ⟨z, le_trans (mul_le_mul_of_nonneg_right
    (show ‖y‖ ≤ (n : ℝ) by simpa [n] using (Nat.lt_floor_add_one ‖y‖).le)
    measureReal_nonneg) (packing_bound L μ f ?_)⟩
  intro i j w hw
  have e : i = j := by
    by_contra hn
    have hl : 1 ≤ |(i.val : ℝ) - j.val| := by
      rw [le_abs]
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from mt Fin.ext hn) with h | h
      · right
        linarith [show (i.val : ℝ) + 1 ≤ j.val by exact_mod_cast h]
      · left
        linarith [show (j.val : ℝ) + 1 ≤ i.val by exact_mod_cast h]
    have hu : |(i.val : ℝ) - j.val| ≤ ‖y‖ := by
      rw [abs_le]
      constructor <;> linarith [hi i, hi j, Nat.cast_nonneg (α := ℝ) i.val,
        Nat.cast_nonneg (α := ℝ) j.val]
    have hp := one_pos.trans_le (hl.trans hu)
    have ht : |((i.val : ℝ) - j.val) / ‖y‖| ≤ 1 := by
      rw [abs_div, abs_of_pos hp, div_le_one hp]
      exact hu
    unfold f at hw
    rw [← sub_smul, ← sub_div] at hw
    have hh := (nearest_segment L hy ht w).trans_lt hw
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne'] at hh
    exact hl.not_gt hh
  subst j
  rw [sub_self, zero_sub, norm_neg] at hw
  exact ⟨rfl, hL w hw⟩

end B0198.Arithmetic

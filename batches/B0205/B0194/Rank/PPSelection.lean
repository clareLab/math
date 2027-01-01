module

public import B0194.Rank.PPLattice

@[expose] public noncomputable section

namespace B0194.PPSubspace

open InvariantSubspace Filter Topology

universe u

variable {ι κ G : Type*} [Group G] [Fintype ι] [Fintype κ]

theorem objective_le (W : InvariantSubspace ι G) (t : ℝ)
    {X : InvariantSubspace ι G} (hx : PPClosure X) :
    dim (W ⊓ X) - t * dim X ≤ dim (W ⊓ selection W t) - t * dim (selection W t) :=
  (selectionProblem W).objective_le_greatestMaximizer t ⟨X, hx⟩

theorem le_selection (W : InvariantSubspace ι G) (t : ℝ)
    {X : InvariantSubspace ι G} (hx : PPClosure X)
    (h : dim (W ⊓ selection W t) - t * dim (selection W t) ≤ dim (W ⊓ X) - t * dim X) :
    X ≤ selection W t :=
  (selectionProblem W).le_greatestMaximizer t ⟨X, hx⟩ fun Y =>
    (objective_le W t Y.2).trans h

theorem selection_self {W : InvariantSubspace ι G} (hw : PPClosure W)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : selection W t = W := by
  let X := selection W t
  have he := objective_le W t hw
  rw [inf_idem] at he
  change _ ≤ dim (W ⊓ X) - t * dim X at he
  have h1 := isDimension.mono (inf_le_left : W ⊓ X ≤ W)
  have h2 := isDimension.mono (inf_le_right : W ⊓ X ≤ X)
  have ha := mul_nonneg ht.le (sub_nonneg.mpr h2)
  have hb := mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr h1)
  have h3 : dim X ≤ dim (W ⊓ X) := by
    by_contra! h
    linarith [mul_pos ht (sub_pos.mpr h)]
  have h4 : dim W ≤ dim (W ⊓ X) := by
    by_contra! h
    linarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr h)]
  exact (eq_of_le_of_dim_le _ _ inf_le_right h3).symm.trans
    (eq_of_le_of_dim_le _ _ inf_le_left h4)

theorem overlap_le (T : L2 (ι × G) →L[ℂ] L2 (κ × G))
    (hT : CommutesWithRightTranslations T)
    {W : InvariantSubspace ι G} {V : InvariantSubspace κ G}
    (hw : ∀ x ∈ W.1, T x ∈ V.1) (X : InvariantSubspace ι G) (Y : InvariantSubspace κ G) :
    dim (W ⊓ X) + dim (V ⊓ Y) ≤ dim (W ⊓ (X ⊓ comapInv T hT Y)) +
      dim (V ⊓ (Y ⊔ mapInv T hT X)) := by
  let U := W ⊓ X
  let B := mapInv T hT U
  have hb : B ≤ V := (mapInv_le_iff T hT).mpr fun x hx =>
    hw x ((inf_le_left : U ≤ W) hx)
  have hb' : B ≤ mapInv T hT X := (mapInv_le_iff T hT).mpr fun _ hx =>
    map_mem_mapInv T hT ((inf_le_right : U ≤ X) hx)
  have hl := isDimension.mono (show (V ⊓ Y) ⊔ B ≤ V ⊓ (Y ⊔ mapInv T hT X) from
    sup_le (inf_le_inf_left V le_sup_left) (le_inf hb (hb'.trans le_sup_right)))
  have h1 := dim_inf_comapInv_add_dim_sup_mapInv T hT U Y
  have h2 := isDimension.modular Y B
  have h3 := isDimension.modular (V ⊓ Y) B
  rw [inf_comm V, inf_assoc, inf_eq_right.mpr hb] at h3
  rw [inf_comm Y V] at h3
  rw [← inf_assoc]
  change dim U + _ ≤ dim (U ⊓ _) + _
  change dim (U ⊓ _) + dim (Y ⊔ B) = _ at h1
  linarith

theorem map_selection_le (T : L2 (ι × G) →L[ℂ] L2 (κ × G))
    (hT : CommutesWithRightTranslations T)
    (hm : ∀ X, PPClosure X → PPClosure (mapInv T hT X))
    (hc : ∀ Y, PPClosure Y → PPClosure (comapInv T hT Y))
    {W : InvariantSubspace ι G} {V : InvariantSubspace κ G}
    (hw : ∀ x ∈ W.1, T x ∈ V.1) (t : ℝ) :
    mapInv T hT (selection W t) ≤ selection V t := by
  let X := selection W t
  let Y := selection V t
  have hx : PPClosure X := selection_mem _ _
  have hy : PPClosure Y := selection_mem _ _
  have hx' : PPClosure (X ⊓ comapInv T hT Y) :=
    DimClosure.binary isDimension hx (hc Y hy) (· ⊓ ·) (fun _ _ => IsPP.inf)
      inf_comm isDimension.dimDist_inf_le
  have hy' : PPClosure (Y ⊔ mapInv T hT X) :=
    DimClosure.binary isDimension hy (hm X hx) (· ⊔ ·) (fun _ _ => IsPP.sup)
      sup_comm isDimension.dimDist_sup_le
  refine le_sup_right.trans (le_selection V t hy' ?_)
  have ha := congrArg (t * ·) (dim_inf_comapInv_add_dim_sup_mapInv T hT X Y)
  rw [mul_add, mul_add] at ha
  have hb := objective_le W t hx'
  have he := overlap_le T hT hw X Y
  change _ ≤ dim (W ⊓ X) - t * dim X at hb
  change dim (V ⊓ Y) - t * dim Y ≤ _
  linarith

theorem matrix_selection {α β : Type u} [Fintype α] [Fintype β]
    (M : Matrix β α (MonoidAlgebra ℂ G))
    {W : InvariantSubspace α G} {V : InvariantSubspace β G}
    (hw : ∀ x ∈ W.1, convolveCLM M x ∈ V.1) (t : ℝ) :
    ∀ x ∈ (selection W t).1, convolveCLM M x ∈ (selection V t).1 :=
  (mapInv_le_iff _ _).mp (map_selection_le _ (convolveCLM_commutes M)
    (fun _ h => h.map M) (fun _ h => h.comap M) hw t)

theorem selection_average (W : InvariantSubspace ι G) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, dim (selection W ((k : ℝ) / n))) / n)
      atTop (𝓝 (dim W)) := by
  let f := fun n k : ℕ => dim (selection W ((k : ℝ) / n))
  have hc : Tendsto (fun n : ℕ => dim W + (Fintype.card ι : ℝ) / n) atTop (𝓝 (dim W)) := by
    simpa using (tendsto_const_nhds (x := dim W)).add
      ((tendsto_const_nhds (x := (Fintype.card ι : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => (selection_bounds W n hn).2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : f n 0 ≤ Fintype.card ι := by
    rw [show (Fintype.card ι : ℝ) = vnDim (⊤ : Submodule ℂ (L2 (ι × G))) from vnDim_top.symm]
    exact vnDim_mono le_top
  have h1 : 0 ≤ f n n := vnDim_nonneg _
  have he := Finset.sum_range_sub' (f n) n
  rw [Finset.sum_sub_distrib] at he
  refine le_trans ?_ (add_le_add_left (selection_bounds W n hn).1 ((Fintype.card ι : ℝ) / n))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  change (∑ k ∈ Finset.range n, f n k) ≤ (∑ k ∈ Finset.range n, f n (k + 1)) + _
  linarith

end B0194.PPSubspace

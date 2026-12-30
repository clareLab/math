module

public import B0194.Rank.TwistedLattice

@[expose] public noncomputable section

namespace B0194.PPSubspace

open InvariantSubspace Filter Topology

universe u

variable {ι κ : Type u} [Fintype ι] [Fintype κ] {G : Type*} [Group G]
  {d : ℕ} {π : G →* Matrix.GeneralLinearGroup (Fin d) ℂ} (h : Twists π)

theorem mapsTo_twisted (A : Matrix κ ι (MonoidAlgebra ℂ G))
    {X : PPSubspace ι G} {Y : PPSubspace κ G}
    (hm : ∀ x ∈ X.1.1, convolveCLM A x ∈ Y.1.1) :
    ∀ x ∈ (twisted h X).1, convolveCLM (twistOf π A) x ∈ (twisted h Y).1 :=
  (isTwisted h X).mono ((isTwisted h Y).comap A) h (fun x hx => hm x hx)

theorem map_twistedSelection (A : Matrix κ ι (MonoidAlgebra ℂ G))
    {W : InvariantSubspace (ι × Fin d) G} {V : InvariantSubspace (κ × Fin d) G}
    (hw : ∀ x ∈ W.1, convolveCLM (twistOf π A) x ∈ V.1) (t : ℝ) :
    ∀ x ∈ (twistedSelection h W t).1.1, convolveCLM A x ∈ (twistedSelection h V t).1.1 := by
  let X := twistedSelection h W t
  let Y := twistedSelection h V t
  let B : PPSubspace ι G :=
    ⟨comapInv (convolveCLM A) (convolveCLM_commutes A) Y.1, Y.2.comap A⟩
  let C : PPSubspace κ G :=
    ⟨mapInv (convolveCLM A) (convolveCLM_commutes A) X.1, X.2.map A⟩
  have he : length (X ⊓ B) + length (Y ⊔ C) = length X + length Y := by
    unfold length
    rw [coe_inf, coe_sup]
    exact dim_inf_comapInv_add_dim_sup_mapInv _ (convolveCLM_commutes A) X.1 Y.1
  have hu : twistedOverlap h W X + twistedOverlap h V Y ≤
      twistedOverlap h W (X ⊓ B) + twistedOverlap h V (Y ⊔ C) := by
    unfold twistedOverlap
    rw [← add_div, ← add_div, twisted_inf, twisted_sup]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hb := ((isTwisted h Y).comap A).unique (isTwisted h B) h
    rw [← hb]
    have hc : mapInv (convolveCLM (twistOf π A)) (convolveCLM_commutes _) (twisted h X) ≤
        twisted h C := (mapInv_le_iff _ _).mpr (mapsTo_twisted h A (X := X) (Y := C)
          (fun _ hx => map_mem_mapInv _ (convolveCLM_commutes A) hx))
    exact (overlap_le _ (convolveCLM_commutes _) (W := W) (V := V) hw
      (twisted h X) (twisted h Y)).trans (add_le_add le_rfl
        (isDimension.mono (inf_le_inf_left V (sup_le_sup le_rfl hc))))
  have hl : C ≤ Y := by
    refine (twistedSelectionProblem h V).le_greatestMaximizer_of_le t C ?_
    have ha := (twistedSelectionProblem h W).objective_le_greatestMaximizer t (X ⊓ B)
    change objective length (twistedOverlap h W) t (X ⊓ B) ≤
      objective length (twistedOverlap h W) t X at ha
    change objective length (twistedOverlap h V) t Y ≤
      objective length (twistedOverlap h V) t (Y ⊔ C)
    unfold objective at ha ⊢
    have hh := congrArg (t * ·) he
    rw [mul_add, mul_add] at hh
    linarith
  exact (mapInv_le_iff _ (convolveCLM_commutes A)).mp (show C.1 ≤ Y.1 from hl)

theorem twistedSelection_average (W : InvariantSubspace (ι × Fin d) G) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      dim (twistedSelection h W ((k : ℝ) / n)).1) / n) atTop (𝓝 (dim W / d)) := by
  let f := fun n k : ℕ => dim (twistedSelection h W ((k : ℝ) / n)).1
  have hc : Tendsto (fun n : ℕ => dim W / d + (Fintype.card ι : ℝ) / n)
      atTop (𝓝 (dim W / d)) := by
    simpa using (tendsto_const_nhds (x := dim W / d)).add
      ((tendsto_const_nhds (x := (Fintype.card ι : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hav (n : ℕ) (hn : 0 < n) :
      (∑ k ∈ Finset.range n, f n (k + 1)) / n ≤ dim W / d ∧
        dim W / d ≤ (∑ k ∈ Finset.range n, f n k) / n := by
    have ha := (twistedSelectionProblem h W).average_le_and_le n hn
    have ht : twistedOverlap h W ⊤ = dim W / d := by
      rw [twistedOverlap, twisted_top, inf_top_eq]
    have hb : twistedOverlap h W ⊥ = 0 := by
      rw [twistedOverlap, twisted_bot, inf_bot_eq, dim, val_bot, vnDim_bot, zero_div]
    have he : length (⊥ : PPSubspace ι G) = 0 := by
      rw [length, coe_bot, dim, val_bot, vnDim_bot]
    rw [ht, hb, he, sub_zero, add_zero] at ha
    exact ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => (hav n hn).2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : f n 0 ≤ Fintype.card ι := by
    rw [show (Fintype.card ι : ℝ) = vnDim (⊤ : Submodule ℂ (L2 (ι × G))) from vnDim_top.symm]
    exact vnDim_mono le_top
  have h1 : 0 ≤ f n n := vnDim_nonneg _
  have he := Finset.sum_range_sub' (f n) n
  rw [Finset.sum_sub_distrib] at he
  refine le_trans ?_ (add_le_add_left (hav n hn).1 ((Fintype.card ι : ℝ) / n))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  change (∑ k ∈ Finset.range n, f n k) ≤ (∑ k ∈ Finset.range n, f n (k + 1)) + _
  linarith

end B0194.PPSubspace

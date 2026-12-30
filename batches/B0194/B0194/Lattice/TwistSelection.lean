module

public import B0194.Lattice.UnitaryTwistData

@[expose] public noncomputable section

namespace B0194.UnitaryTwistData

open Filter Topology

variable {ι ρ H : Type*} [Group H] [Fintype ι] [Fintype ρ] {d : ℕ}
  (F : UnitaryTwistData ι H d) (E : UnitaryTwistData ρ H d)
  (T : L2 (ι × H) →L[ℂ] L2 (ρ × H))
  (S : L2 ((ι × Fin d) × H) →L[ℂ] L2 ((ρ × Fin d) × H))

def Intertwines : Prop :=
  ∀ x y, S (F.action x) = E.action y →
    ∀ a, T (ampliationComponent a x) = ampliationComponent a y

variable {F E T S}

theorem Intertwines.map (h : F.Intertwines E T S)
    (X : InvariantSubspace ι H) (Y : InvariantSubspace ρ H)
    (hm : ∀ x ∈ X.1, T x ∈ Y.1) :
    ∀ z ∈ (F.transform X).1, S z ∈ (E.transform Y).1 := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := (F.mem_transform X z).mp hz
  obtain ⟨y, hy⟩ := E.action_bijective.surjective (S (F.action x))
  rw [← hy, action_mem_transform_iff]
  intro a
  rw [← h x y hy.symm a]
  exact hm _ (hx a)

theorem Intertwines.selection (h : F.Intertwines E T S)
    (hT : CommutesWithRightTranslations T) (hS : CommutesWithRightTranslations S)
    {W : InvariantSubspace (ι × Fin d) H} {Z : InvariantSubspace (ρ × Fin d) H}
    (hw : ∀ x ∈ W.1, S x ∈ Z.1) (t : ℝ) :
    ∀ y ∈ (F.selection W t).1, T y ∈ (E.selection Z t).1 := by
  refine F.isDimScalingInfHom.map_greatestMaximizer_le E.isDimScalingInfHom T hT S hS h.map ?_ hw t
  intro Y z _ hz
  obtain ⟨x, rfl⟩ := F.action_bijective.surjective z
  obtain ⟨y, hy, he⟩ := (E.mem_transform Y _).mp hz
  rw [action_mem_transform_iff]
  intro a
  change T (ampliationComponent a x) ∈ Y.1
  rw [h x y he.symm a]
  exact hy a

variable (F)

theorem selection_average (W : InvariantSubspace (ι × Fin d) H) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n,
      InvariantSubspace.dim (F.selection W ((k : ℝ) / n))) / n) atTop
      (𝓝 (InvariantSubspace.dim W / d)) := by
  let f := fun n k : ℕ => InvariantSubspace.dim (F.selection W ((k : ℝ) / n))
  have hb : InvariantSubspace.dim (⊥ : InvariantSubspace ι H) = 0 := by
    rw [InvariantSubspace.dim, InvariantSubspace.val_bot, vnDim_bot]
  have hf : normalizedIntersectionDim F.transform d W ⊥ = 0 := by
    have e : InvariantSubspace.dim (W ⊓ F.transform ⊥) = 0 := by
      have ha := InvariantSubspace.isDimension.mono
        (show W ⊓ F.transform ⊥ ≤ F.transform ⊥ from inf_le_right)
      rw [F.isDimScalingInfHom.dim_map, hb, mul_zero] at ha
      have hl := InvariantSubspace.isDimension.mono (bot_le : ⊥ ≤ W ⊓ F.transform ⊥)
      rw [InvariantSubspace.dim, InvariantSubspace.val_bot, vnDim_bot] at hl
      exact le_antisymm ha hl
    rw [normalizedIntersectionDim, e, zero_div]
  have ht : normalizedIntersectionDim F.transform d W ⊤ = InvariantSubspace.dim W / d := by
    rw [normalizedIntersectionDim, transform_top, inf_top_eq]
  have hc : Tendsto (fun n : ℕ => InvariantSubspace.dim W / d + (Fintype.card ι : ℝ) / n)
      atTop (𝓝 (InvariantSubspace.dim W / d)) := by
    simpa using (tendsto_const_nhds (x := InvariantSubspace.dim W / d)).add
      ((tendsto_const_nhds (x := (Fintype.card ι : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hav (n : ℕ) (hn : 0 < n) :
      (∑ k ∈ Finset.range n, f n (k + 1)) / n ≤ InvariantSubspace.dim W / d ∧
        InvariantSubspace.dim W / d ≤ (∑ k ∈ Finset.range n, f n k) / n := by
    have h := (F.isDimScalingInfHom.isSelectionProblem W).average_le_and_le n hn
    rw [ht, hf, hb, sub_zero, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun n hn => (hav n hn).2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h0 : f n 0 ≤ Fintype.card ι := by
    rw [show (Fintype.card ι : ℝ) = vnDim (⊤ : Submodule ℂ (L2 (ι × H))) from vnDim_top.symm]
    exact vnDim_mono le_top
  have h1 : 0 ≤ f n n := by
    rw [← hb]
    exact InvariantSubspace.isDimension.mono bot_le
  have he := Finset.sum_range_sub' (f n) n
  rw [Finset.sum_sub_distrib] at he
  refine le_trans ?_ (add_le_add_left (hav n hn).1 ((Fintype.card ι : ℝ) / n))
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  change (∑ k ∈ Finset.range n, f n k) ≤ _
  linarith

end B0194.UnitaryTwistData

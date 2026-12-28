module

public import B0176.Valuation.SphericallyComplete

@[expose] public section

noncomputable section

namespace B0176

universe u v w

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

theorem exists_mem_bounded_cosets (hb : BoundedBallChainsIntersect v) {J : Type w}
    (c : J → K) (H : J → AddSubgroup K) (hH : ∀ j, IsIntegerModule v (H j))
    (hint : ∀ j j', ∃ z, z - c j ∈ H j ∧ z - c j' ∈ H j')
    (hbound : (∀ j, H j = ⊥) ∨ ∃ a : K, a ≠ 0 ∧ ∀ j, a ∈ H j) :
    ∃ z, ∀ j, z - c j ∈ H j := by
  by_cases hmin : ∃ i, ∀ j, H i ≤ H j
  · obtain ⟨i, hi⟩ := hmin
    refine ⟨c i, fun j => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hint i j
    exact coset_subset (hi j) hz hz' (by rw [sub_self]; exact (H i).zero_mem)
  push Not at hmin
  cases isEmpty_or_nonempty J with
  | inl he => exact ⟨0, fun j => isEmptyElim j⟩
  | inr hn =>
    obtain ⟨a, ha, haH⟩ := hbound.resolve_left (by
      intro h
      obtain ⟨i⟩ := hn
      obtain ⟨j, hj⟩ := hmin i
      exact hj (by rw [h]; exact bot_le))
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr ha)
    have hstep : ∀ i, ∃ j r, closedBall v (c j) r ⊆ {x | x - c i ∈ H i} ∧ r ≤ γ ∧
        ∀ x, x - c j ∈ H j → x ∈ closedBall v (c j) r := by
      intro i
      obtain ⟨j, hj⟩ := hmin i
      have hji := ((hH i).le_total (hH j)).resolve_left hj
      obtain ⟨b, hbi, hbj⟩ := Set.not_subset.mp hj
      have hb0 : b ≠ 0 := fun h => hbj (h ▸ (H j).zero_mem)
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp ((v.ne_top_iff).mpr hb0)
      refine ⟨j, r, fun x hx => ?_, ?_, fun x hx => ?_⟩
      · obtain ⟨z, hz, hz'⟩ := hint j i
        have hc := coset_subset hji hz hz' (z := c j) (by rw [sub_self]; exact (H j).zero_mem)
        have hx' := (hH i).mem_of_val_le hbi hb0 (x := x - c j) (hr ▸ hx)
        simpa using (H i).add_mem hx' hc
      · rw [← WithTop.coe_le_coe, hr, hγ]
        exact ((hH j).val_lt (haH j) hbj).le
      · show (r : WithTop Γ) ≤ v (x - c j)
        rw [hr]
        exact ((hH j).val_lt hx hbj).le
    choose j r hs hr ht using hstep
    let p : J → K × Γ := fun i => (c (j i), r i)
    have hc : IsChain (fun p q : K × Γ => closedBall v p.1 p.2 ⊆ closedBall v q.1 q.2)
        (Set.range p) := by
      rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ _
      obtain ⟨z, hz, hz'⟩ := hint (j i) (j k)
      rcases le_total (r i) (r k) with h | h
      · exact Or.inr (closedBall_subset (ht k z hz') (ht i z hz) h)
      · exact Or.inl (closedBall_subset (ht i z hz) (ht k z hz') h)
    obtain ⟨z, hz⟩ := hb _ hc ⟨γ, by
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hr i⟩
    exact ⟨z, fun i => hs i (hz _ ⟨i, rfl⟩)⟩

end B0176

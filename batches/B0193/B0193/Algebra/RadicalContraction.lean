module

public import B0193.Algebra.RadicalDivisibility

public section

namespace B0193

theorem radical_contraction : Statements.RadicalContraction := by
  intro R M _ _ _ _ _ _ _ _ _ _ _ S hS hs U ho
  obtain ⟨W, hw, hu⟩ := open_submodule (R := R) U ho
  have : Finite (M ⧸ W) := AddSubgroup.quotient_finite_of_isOpen W.toAddSubgroup hw
  let f := fun n => W.mkQ '' S n
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hex : ∃ n, f n ⊆ f (n + 1) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨i, he.symm ▸ Set.image_mono (hS (show i + 1 ≤ j from h))⟩
    · exact ⟨j, he ▸ Set.image_mono (hS (show j + 1 ≤ i from h))⟩
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, Set.Subset.trans ?_ hu⟩
  apply radical_divisibility R M W (W.toAddSubgroup.isClosed_of_isOpen hw)
  intro x hx
  obtain ⟨z, hz, hez⟩ := hn ⟨x, hx, rfl⟩
  obtain ⟨y, hy, r, hr, rfl⟩ := hs n z hz
  exact ⟨y, hy, r, hr, (Submodule.Quotient.eq W).mp hez.symm⟩

end B0193

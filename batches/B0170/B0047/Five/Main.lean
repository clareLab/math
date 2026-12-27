module

public import B0047.Cut.Instances
public import B0047.Five.Boundary
public import B0047.Five.Decomposition
public import B0047.Five.Merge

@[expose] public section

namespace B0047

theorem h5Nat_merge_eq : ∀ x y : Site5, x.idx < y.idx → ∀ T : Finset (Fin 6),
    (starDecomp x y).1 * h5Nat (Finset.univ.filter fun v => mergeMap x y v ∈ T) =
      starDecompSum (starDecomp x y).2 T := by
  decide +kernel

theorem starDecomp_denom_pos : ∀ x y : Site5, 0 < (starDecomp x y).1 := by
  decide

theorem merged_isMinCutTable (x y : Site5) (h : x.idx < y.idx) :
    IsMinCutTable (merged x y) := by
  have hD : ((starDecomp x y).1 : ℝ) ≠ 0 := by exact_mod_cast (starDecomp_denom_pos x y).ne'
  have e : merged x y = fun T => (starDecompSum (starDecomp x y).2 T : ℝ) / (starDecomp x y).1 := by
    funext T
    rw [merged, bulk5_eq, ← h5Nat_merge_eq x y h T, eq_div_iff hD, Nat.cast_mul, mul_comm]
  rw [e]
  exact isMinCutTable_starDecompSum _ _ (Nat.cast_nonneg _)

theorem five_grouping (φ : Site5 → Party5) :
    SatisfiesHolographicEntropyInequalities
      fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S) := by
  have key : ∀ x y : Site5, x.idx < y.idx → φ x = φ y →
      SatisfiesHolographicEntropyInequalities
        fun S => bulk5 (Finset.univ.filter fun v => φ v ∈ S) := by
    intro x y hlt he
    refine fun _ hF => hF.2 _ ?_
    have hpb := (merged_isMinCutTable x y hlt).pullback fun k => φ (mergeRep y k)
    convert hpb using 2 with S
    simp only [merged]
    refine congrArg bulk5 ?_
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mergeRep_mergeMap x y v hlt]
    split_ifs with hv
    · rw [hv, he]
    · exact Iff.rfl
  obtain ⟨x, y, hxy, he⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by decide)
  rcases lt_trichotomy x.idx y.idx with h | h | h
  · exact key x y h he
  · exact absurd (Site5.idx_injective h) hxy
  · exact key y x h he.symm

end B0047

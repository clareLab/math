module

public import B0192.Tree.EdgeOrbitPath

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}
  {Δ : SimpleGraph T.V}

theorem generator_of_nonpower {w a : G} (hw : w ≠ 1)
    (hp : ∀ b : G, ∀ n : ℕ, 2 ≤ n → w ≠ b ^ n) (ha : w ∈ Subgroup.zpowers a) :
    w = a ∨ w = a⁻¹ := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ha
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast] at hk
    have hn : n < 2 := lt_of_not_ge (fun h => hp a n h hk.symm)
    have h0 : n ≠ 0 := by
      rintro rfl
      exact hw (hk.symm.trans (pow_zero a))
    rw [show n = 1 by omega, pow_one] at hk
    exact Or.inl hk.symm
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow] at hk
    have hn : n + 1 < 2 := lt_of_not_ge (fun h => hp a⁻¹ _ h hk.symm)
    rw [show n + 1 = 1 by omega, pow_one] at hk
    exact Or.inr hk.symm

theorem exists_generator_of_edge_orbit (hd : Δ ≤ T.graph)
    (hi : ∀ g : G, ∀ {v z}, Δ.Adj v z → Δ.Adj (g • v) (g • z))
    (ht : ∀ g : G, (Δ ⊓ T.edgeComplement x y).Reachable x (g • x) → g = 1)
    {w : G} (hw : w ≠ 1) (hp : ∀ b : G, ∀ n : ℕ, 2 ≤ n → w ≠ b ^ n)
    (hq : (Δ.deleteEdges {s(x, y)}).Reachable x (w • x)) :
    ∃ a : G, (w = a ∨ w = a⁻¹) ∧ (Δ ⊓ T.edgeComplement x y).Reachable x (a • y) ∧
      ∀ U : Subgroup G, T.componentStabilizer x y x ≤ U → w ∈ U → U = ⊤ := by
  obtain ⟨a, ha⟩ := reachable_smul_of_exit (T := T) hd ht hw hq
  have hh : w ∈ Subgroup.zpowers a := by
    refine reachable_generation (T := T) hd hi _ (fun g hg => ?_) a
      (Subgroup.mem_zpowers a) ha w (hq.mono ?_)
    · rw [ht g hg]
      exact Subgroup.one_mem _
    exact fun _ _ h => (deleteEdges_adj.mp h).1
  have he := generator_of_nonpower hw hp hh
  refine ⟨a, he, ha, fun U hu hm => eq_top_iff.mpr fun g _ => ?_⟩
  have hu' : a ∈ U := by
    rcases he with e | e
    · rwa [← e]
    rwa [← inv_mem_iff, ← e]
  refine reachable_generation (T := T) (x := x) (y := y) le_rfl (fun k => T.map_adj k) U
    (fun z hz => hu ?_) a hu' ?_ g (T.isTree.connected.preconnected _ _)
  · exact (T.mem_componentStabilizer x y x z).mpr (hz.symm.mono inf_le_right)
  exact ha.mono (inf_le_inf hd le_rfl)

end B0192.TreeAction

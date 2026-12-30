module

public import B0192.Tree.EdgeOrbitStabilizer

public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {G : Type u} [Group G] {T : TreeAction G} {x y : T.V}
  {Δ Λ : SimpleGraph T.V}

theorem trivial_stabilizers_of_nonpower (hd : Δ ≤ T.graph)
    (hi : ∀ g : G, ∀ {v z}, Δ.Adj v z → Δ.Adj (g • v) (g • z))
    (ht : ∀ v, ∀ g : G, (Δ ⊓ T.edgeComplement x y).Reachable v (g • v) → g = 1)
    {w : G} (hw : w ≠ 1) (hp : ∀ b : G, ∀ n : ℕ, 2 ≤ n → w ≠ b ^ n)
    (hq : (Δ.deleteEdges {s(x, y)}).Reachable x (w • x))
    (hl : Λ ≤ Δ) (hj : ∀ g : G, ∀ {v z}, Λ.Adj v z → Λ.Adj (g • v) (g • z))
    (hn : ¬ Λ.Reachable x (w • x)) :
    ∀ v, ∀ g : G, Λ.Reachable v (g • v) → g = 1 := by
  let D := Δ ⊓ T.edgeComplement x y
  by_cases h : Λ.Adj x y
  · apply trivial_stabilizers_of_separation (T := T) (x := x) (y := y) (hl.trans hd) hj
      (fun v g hg => ht v g (hg.mono (inf_le_inf hl le_rfl)))
    intro a ha
    have hu : w ∈ Subgroup.zpowers a := by
      refine reachable_generation (T := T) hd hi _ (fun g hg => ?_) a
        (Subgroup.mem_zpowers a) (x := x) (y := y)
        (ha.mono (inf_le_inf hl le_rfl)) w (hq.mono ?_)
      · rw [ht x g hg]
        exact Subgroup.one_mem _
      exact fun _ _ he => (deleteEdges_adj.mp he).1
    have hv : Λ.Reachable x (a • x) :=
      (ha.mono inf_le_left).trans (hj a h.symm).reachable
    apply hn
    rcases generator_of_nonpower hw hp hu with he | he
    · rwa [he]
    rw [he]
    have hm : Λ.Reachable (a⁻¹ • a • x) (a⁻¹ • x) :=
      hv.symm.map (⟨fun v => a⁻¹ • v, hj a⁻¹⟩ : Λ →g Λ)
    rwa [inv_smul_smul] at hm
  have he : Λ ≤ D := by
    intro b c hbc
    refine ⟨hl hbc, hd (hl hbc), ?_, ?_⟩
    · rintro ⟨k, rfl, rfl⟩
      have hh := hj k⁻¹ hbc
      rw [inv_smul_smul, inv_smul_smul] at hh
      exact h hh
    rintro ⟨k, rfl, rfl⟩
    have hh := hj k⁻¹ hbc.symm
    rw [inv_smul_smul, inv_smul_smul] at hh
    exact h hh
  exact fun v g hg => ht v g (hg.mono he)

theorem edgeComplement_eq_deleteEdges (T : TreeAction G) (x y : T.V) :
    T.edgeComplement x y = T.graph.deleteEdges (Set.range fun g : G => s(g • x, g • y)) := by
  ext a b
  rw [deleteEdges_adj]
  constructor
  · rintro ⟨h, hl, hr⟩
    refine ⟨h, ?_⟩
    rintro ⟨g, hg⟩
    rcases Sym2.eq_iff.mp hg with he | he
    · exact hl ⟨g, he⟩
    exact hr ⟨g, he⟩
  rintro ⟨h, hn⟩
  refine ⟨h, ?_, ?_⟩
  · rintro ⟨g, he⟩
    exact hn ⟨g, Sym2.eq_iff.mpr (Or.inl he)⟩
  rintro ⟨g, he⟩
  exact hn ⟨g, Sym2.eq_iff.mpr (Or.inr he)⟩


end B0192.TreeAction

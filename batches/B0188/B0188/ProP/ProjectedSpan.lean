module

public import B0188.ProP.ColumnBound

@[expose] public section

open B0176 B0183

noncomputable section

namespace B0188

open LinearMap Module Filter

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {k : Type u} [Field k] {a c : ℕ} (M : Mat (completedGroupAlgebra G k) a c)
  {ι : Type w}

local notation "A" => completedGroupAlgebra G k

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem cyclicImage_span_le (U : OpenNormalSubgroup G) (y : ι → Fin a → A)
    (x : Fin a → A) (hx : x ∈ Submodule.span k (Set.range y)) :
    cyclicImage U x ≤ ⨆ j, cyclicImage U (y j) := by
  let L := ⨆ j, cyclicImage U (y j)
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    exact le_iSup (fun j => cyclicImage U (y j)) j
  | zero =>
    rintro _ ⟨v, rfl⟩
    rw [map_zero, show columnAction (0 : Fin a → MonoidAlgebra k (GroupQuotient U)) v = 0 by
      funext i; exact zero_mul _]
    exact L.zero_mem
  | add y z _ _ hy hz =>
    rintro _ ⟨v, rfl⟩
    rw [map_add, show columnAction (projectedColumn U k a y + projectedColumn U k a z) v =
      columnAction (projectedColumn U k a y) v + columnAction (projectedColumn U k a z) v by
        funext i; exact add_mul _ _ _]
    exact L.add_mem (hy (mem_range_self _ _)) (hz (mem_range_self _ _))
  | smul r z _ hz =>
    rintro _ ⟨v, rfl⟩
    rw [map_smul, show columnAction (r • projectedColumn U k a z) v =
      r • columnAction (projectedColumn U k a z) v by
        funext i; exact smul_mul_assoc r (projectedColumn U k a z i) v]
    exact L.smul_mem r (hz (mem_range_self _ _))

theorem exists_column_of_projected_span (V U : OpenNormalSubgroup G) (B : Set (Fin a → A))
    (x : Fin a → A) (hx : projectedColumn V k a x ∈
      Submodule.span k (projectedColumn V k a '' B))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ y ∈ B, integralRank (adjoinColumn M y) U ≤ integralRank M U + ε) :
    ∃ z : Fin a → A, projectedColumn V k a z = projectedColumn V k a x ∧
      integralRank (adjoinColumn M z) U ≤ integralRank M U +
        finrank k (Fin a → MonoidAlgebra k (GroupQuotient V)) * ε := by
  classical
  obtain ⟨T, ht, he, hi⟩ := exists_linearIndependent k (projectedColumn V k a '' B)
  have : Finite T := hi.finite
  let _ := Fintype.ofFinite T
  choose y hy hpy using fun i : T => ht i.property
  have hr : projectedColumn V k a '' Set.range y = T := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hpy]
      exact i.property
    · intro hz
      exact ⟨_, ⟨⟨z, hz⟩, rfl⟩, hpy ⟨z, hz⟩⟩
  rw [← he, ← hr, ← Submodule.map_span] at hx
  obtain ⟨z, hz, hez⟩ := hx
  refine ⟨z, hez, ?_⟩
  have h := integralRank_family_le M U y (adjoinColumn M z)
    (by rw [columnImage_adjoinColumn]; exact sup_le_sup_left (cyclicImage_span_le U y z hz) _)
    ε (fun i => hb _ (hy i))
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi.fintype_card_le_finrank) hε))

end B0188

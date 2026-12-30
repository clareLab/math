module

public import B0192.GraphRing.PathDecomposition

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Matrix MulAction

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {U : DivRep (X.treeRing T i)} {H : Subgroup (⊤ : Subgroup G)}

def HasPathRankBound (T : TreeAction G) (X : CrossedProduct K G)
    (D : DivRep (X.sub ⊤)) (H : Subgroup (⊤ : Subgroup G)) (n : ℕ) : Prop :=
  ∀ (μ κ : Type) [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
    (x : μ → T.V) (y z : κ → T.V), (∀ b, y b = z b ∨ T.graph.Adj (y b) (z b)) →
    ∀ A : Matrix μ κ (X.subgroupRing H), X.IsPathMatrix H x y z n A →
      ∃ χ : H →* Multiplicative ℤ, (∃ h, χ h ≠ 1) ∧
        columnRank (A.map (X.subgroupTwist D χ)) ≤ columnRank (A.map (X.subgroupMap D H))

theorem HasPathRankBound.walk {D : DivRep (X.sub ⊤)} {n : ℕ}
    (h : HasPathRankBound T X D H n)
    {d e : T.V} (q : T.graph.Walk d e)
    {μ κ : Type} [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
    {x : μ → T.V} {y z : κ → T.V} (hy : ∀ b, y b = z b ∨ T.graph.Adj (y b) (z b))
    {A : Matrix μ κ (X.subgroupRing H)} (ha : X.IsPathMatrix H x y z n A)
    (a : μ) (b : κ) (c : X.subgroupRing H) (hc : X.IsIncidenceEntry H (x a) e c)
    (hb : y b = d) :
    ∃ χ : H →* Multiplicative ℤ, (∃ u, χ u ≠ 1) ∧
      columnRank ((A + single a b c).map (X.subgroupTwist D χ)) ≤
        columnRank ((A + single a b c).map (X.subgroupMap D H)) := by
  induction q generalizing μ κ with
  | nil =>
    subst_vars
    exact h _ _ x y z hy _ (ha.add_supported a b c hc)
  | @cons d e v hadj q ih =>
    have hy' : ∀ k : κ ⊕ Unit,
        Sum.elim y (fun _ => e) k = Sum.elim z (fun _ => y b) k ∨
          T.graph.Adj (Sum.elim y (fun _ => e) k) (Sum.elim z (fun _ => y b) k) := by
      rintro (j | ⟨⟩)
      · exact hy j
      · exact Or.inr (show T.graph.Adj e (y b) by rw [hb]; exact hadj.symm)
    obtain ⟨χ, hχ, hl⟩ := ih hy' (ha.extend b e) (.inl a) (.inr ()) hc rfl
    rw [columnRank_single_extension, columnRank_single_extension] at hl
    exact ⟨χ, hχ, Nat.le_of_add_le_add_right hl⟩

theorem hasPathRankBound (hG : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v)) (hu : U.IsUniversal)
    (hr : IsSylvesterDomain (X.treeRing T i)) (hn : H ≠ ⊥) (hf : H.FG) (n : ℕ) :
    HasPathRankBound T X (X.treeRep T i U) H n := by
  induction n with
  | zero =>
    intro μ κ _ _ _ _ x y z hy A ha
    cases ha with
    | incidence A ha => exact exists_subgroupTwist_of_edge_support hG hi hu hr hn hf hy A ha
  | succ n ih =>
    intro μ κ _ _ _ _ x y z hy A ha
    cases ha with
    | add h a b v c hc =>
      obtain ⟨q⟩ := T.isTree.connected.preconnected (y b) v
      exact ih.walk q hy h a b c hc rfl

theorem exists_subgroupTwist_of_isSylvesterDomain (hG : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v)) (hu : U.IsUniversal)
    (hr : IsSylvesterDomain (X.treeRing T i)) (hn : H ≠ ⊥) (hf : H.FG)
    {μ κ : Type} [Fintype μ] [Fintype κ] (A : Matrix μ κ (X.subgroupRing H)) :
    let D := X.treeRep T i U
    ∃ χ : H →* Multiplicative ℤ, (∃ h, χ h ≠ 1) ∧
      columnRank (A.map (X.subgroupTwist D χ)) ≤ columnRank (A.map (X.subgroupMap D H)) := by
  classical
  obtain ⟨v⟩ := T.isTree.connected.nonempty
  obtain ⟨n, ha⟩ := exists_pathMatrix A (fun _ => v) (fun _ => v) (fun _ => v)
  exact hasPathRankBound hG hi hu hr hn hf n _ _ _ _ _ (fun _ => Or.inl rfl) A ha

end B0192.CrossedProduct

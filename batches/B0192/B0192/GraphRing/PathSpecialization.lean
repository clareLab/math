module

public import B0192.GraphRing.AdjacentColumns

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {D B : DivRep (X.sub ⊤)}

def HasPathSpecialization (T : TreeAction G) (X : CrossedProduct K G)
    (D B : DivRep (X.sub ⊤)) (n : ℕ) : Prop :=
  ∀ (μ κ : Type) [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
    (x : μ → T.V) (y z : κ → T.V), (∀ b, T.graph.Adj (y b) (z b)) →
    ∀ A : Matrix μ κ (X.subgroupRing ⊤), X.IsPathMatrix ⊤ x y z n A →
      columnRank (A.map (X.subgroupMap B ⊤)) ≤ columnRank (A.map (X.subgroupMap D ⊤))

theorem HasPathSpecialization.walk {n : ℕ} (h : HasPathSpecialization T X D B n)
    {d e : T.V} (q : T.graph.Walk d e)
    {μ κ : Type} [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
    {x : μ → T.V} {y z : κ → T.V} (hy : ∀ b, T.graph.Adj (y b) (z b))
    {A : Matrix μ κ (X.subgroupRing ⊤)} (ha : X.IsPathMatrix ⊤ x y z n A)
    (a : μ) (b : κ) (c : X.subgroupRing ⊤) (hc : X.IsIncidenceEntry ⊤ (x a) e c)
    (hb : y b = d) :
    columnRank ((A + single a b c).map (X.subgroupMap B ⊤)) ≤
      columnRank ((A + single a b c).map (X.subgroupMap D ⊤)) := by
  induction q generalizing μ κ with
  | nil =>
    subst_vars
    exact h _ _ x y z hy _ (ha.add_supported a b c hc)
  | @cons d e v hadj q ih =>
    have hy' : ∀ k : κ ⊕ Unit,
        T.graph.Adj (Sum.elim y (fun _ => e) k) (Sum.elim z (fun _ => y b) k) := by
      rintro (j | ⟨⟩)
      · exact hy j
      · change T.graph.Adj e (y b)
        rw [hb]
        exact hadj.symm
    have hl := ih hy' (ha.extend b e) (.inl a) (.inr ()) hc rfl
    rw [columnRank_single_extension, columnRank_single_extension] at hl
    exact Nat.le_of_add_le_add_right hl

variable {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} {U : DivRep (X.treeRing T i)}
  (hi : ∀ v, X.IsHughesFree _ (i v)) (hu : U.IsUniversal)
  (hr : IsSylvesterDomain (X.treeRing T i)) (hd : X.IsHughesFree ⊤ (X.treeRep T i U))
  (B : DivRep (X.sub ⊤)) (hv : ∀ v : T.V, IsLewin (stabilizer G v))
  (hc : ∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w))

include hi hu hr hd hv hc

theorem hasPathSpecialization (n : ℕ) : HasPathSpecialization T X (X.treeRep T i U) B n := by
  induction n with
  | zero =>
    intro μ κ _ _ _ _ x y z hy A ha
    cases ha with
    | incidence A ha => exact columnRank_le_of_adjacent_columns hi hu hr hd B hv hc hy A ha
  | succ n ih =>
    intro μ κ _ _ _ _ x y z hy A ha
    cases ha with
    | add h a b v c h' =>
      obtain ⟨q⟩ := T.isTree.connected.preconnected (y b) v
      exact ih.walk q hy h a b c h' rfl

theorem rightRank_le_treeRep_of_adj {v w : T.V} (h : T.graph.Adj v w)
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) (X.sub ⊤)) :
    rightRank (A.map B.map) ≤ rightRank (A.map (X.treeRep T i U).map) := by
  have he : (⊤ : Subgroup G) ≤ (⊤ : Subgroup (⊤ : Subgroup G)).map
      (⊤ : Subgroup G).subtype :=
    fun g hg => ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
  let C := A.map (Subring.inclusion (X.sub_mono he))
  obtain ⟨k, hk⟩ := exists_pathMatrix (H := ⊤) C (fun _ => v) (fun _ => v) (fun _ => w)
  rw [rightRank_eq_columnRank, rightRank_eq_columnRank]
  exact hasPathSpecialization hi hu hr hd B hv hc k _ _ _ _ _ (fun _ => h) C hk

end B0192.CrossedProduct

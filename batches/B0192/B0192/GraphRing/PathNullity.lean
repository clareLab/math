module

public import B0192.GraphRing.DivisionClosure
public import B0192.GraphRing.PathDecomposition

@[expose] public section

namespace B0192

open Matrix MulAction

universe u

theorem NullityBound.of_single_extension {R S : Type*} [Ring R] [Ring S] {P : Prop}
    (hs : P → SplitRankCondition S) {μ κ : Type} [Fintype μ] [Fintype κ]
    [DecidableEq μ] [DecidableEq κ] (f : R →+* S) (A : Matrix μ κ R) (a : μ) (b : κ) (z : R)
    (h : NullityBound P ((fromBlocks A 0 (single () b (-1)) (1 : Matrix Unit Unit R) +
      single (Sum.inl a) (Sum.inr ()) z).map f)) :
    NullityBound P ((A + single a b z).map f) := by
  have he : (fromBlocks A 0 (single () b (-1)) (1 : Matrix Unit Unit R) +
      single (Sum.inl a) (Sum.inr ()) z).map f =
      fromBlocks (A.map f) (single a () (f z)) (-(single () b (1 : S))) 1 := by
    ext (i | i) (j | j) <;> simp [Matrix.single_apply]
    all_goals split <;> simp
  rw [he] at h
  have hh : (A + single a b z).map f =
      A.map f + single a () (f z) * (1 : Matrix Unit Unit S) * single () b (1 : S) := by
    rw [Matrix.mul_one]
    ext i j
    by_cases h : a = i <;> by_cases k : b = j <;> simp [h, k]
  rw [hh]
  exact NullityBound.of_schurComplement hs _ _ _ 1 1 (one_mul _) (one_mul _) h

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] {X : CrossedProduct K G}
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {P : Prop}

def HasPathNullity (T : TreeAction G) (X : CrossedProduct K G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))) (P : Prop) (n : ℕ) : Prop :=
  ∀ (μ κ : Type) [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
    (x : μ → T.V) (y z : κ → T.V), (∀ b, y b = z b ∨ T.graph.Adj (y b) (z b)) →
    ∀ A : Matrix μ κ (X.subgroupRing ⊤), X.IsPathMatrix ⊤ x y z n A →
      NullityBound P (A.map (X.subgroupRingMap T i ⊤))

theorem HasPathNullity.walk {n : ℕ} (h : HasPathNullity T X i P n)
    (hs : P → SplitRankCondition (X.treeRing T i)) {d e : T.V} (q : T.graph.Walk d e)
    {μ κ : Type} [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
    {x : μ → T.V} {y z : κ → T.V} (hy : ∀ b, y b = z b ∨ T.graph.Adj (y b) (z b))
    {A : Matrix μ κ (X.subgroupRing ⊤)} (ha : X.IsPathMatrix ⊤ x y z n A)
    (a : μ) (b : κ) (c : X.subgroupRing ⊤) (hc : X.IsIncidenceEntry ⊤ (x a) e c)
    (hb : y b = d) : NullityBound P ((A + single a b c).map (X.subgroupRingMap T i ⊤)) := by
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
    exact NullityBound.of_single_extension hs _ _ _ _ _
      (ih hy' (ha.extend b e) (.inl a) (.inr ()) hc rfl)

theorem isSylvesterDomain_treeRing_iff (hi : ∀ v, (i v).IsEpic) :
    IsSylvesterDomain (X.treeRing T i) ↔
      ∀ (μ κ : Type) [Fintype μ] [Fintype κ] [DecidableEq μ] [DecidableEq κ]
        (x : μ → T.V) (y z : κ → T.V), (∀ b, y b = z b ∨ T.graph.Adj (y b) (z b)) →
        ∀ A : Matrix μ κ (X.subgroupRing ⊤),
          (∀ a b, X.IsSupportedOnEdge ⊤ (x a) (y b) (z b) (A a b)) →
          SatisfiesNullity (A.map (X.subgroupRingMap T i ⊤)) := by
  constructor
  · intro h μ κ _ _ _ _ x y z hy A ha
    exact h.satisfiesNullity _
  intro h
  apply X.isSylvesterDomain_treeRing_of_nullity T i hi
  intro P hs μ κ _ _ _ _ A
  have h' (n : ℕ) : HasPathNullity T X i P n := by
    induction n with
    | zero =>
      intro α β _ _ _ _ x y z hy B hb
      cases hb with
      | incidence B hB => exact (h _ _ x y z hy B hB).bound _
    | succ n ih =>
      intro α β _ _ _ _ x y z hy B hb
      cases hb with
      | add ha a b v c hc =>
        obtain ⟨q⟩ := T.isTree.connected.preconnected (y b) v
        exact ih.walk hs q hy ha a b c hc rfl
  obtain ⟨v⟩ := T.isTree.connected.nonempty
  obtain ⟨n, ha⟩ := exists_pathMatrix A (fun _ => v) (fun _ => v) (fun _ => v)
  exact h' n _ _ _ _ _ (fun _ => Or.inl rfl) A ha

end CrossedProduct

end B0192

module

public import B0192.Complex.PathLabels
public import B0192.Tree.Projection
public import B0192.GraphRing.ConjugateSubgroups

public section

namespace B0192.PolygonalComplex

open MulAction

universe u

variable {X : PolygonalComplex.{u}} {x : X.V} {S : Set X.D} {e : X.E}

theorem reachable_cosets (h : ∀ a ∈ S, e ∉ (X.boundary a).edges) (x : X.V) :
    let A := X.edgeSubgroup S e
    let W : Set (X.Presentation S ⧸ A.subtype.range) :=
      {v | ∃ y, ∃ p : X.Path x y, ↑(X.projection S p.word) = v}
    ((isHNN_of_avoids h).cosetGraph.induce W).Connected := by
  intro A W
  let q := X.projection S
  let Δ := (isHNN_of_avoids h).cosetGraph.induce W
  let v (y : X.V) (p : X.Path x y) : W := ⟨↑(q p.word), y, p, rfl⟩
  have hh {a b : X.V} (p : X.Path a b) (r : X.Path x a) :
      Δ.Reachable (v a r) (v b (r.append p)) := by
    induction p with
    | nil =>
      have he : v _ (r.append (.nil _)) = v _ r := by
        apply Subtype.ext
        simp [v, EdgePath.word]
      rw [he]
    | edge i =>
      by_cases hi : i = e
      · subst i
        apply SimpleGraph.Adj.reachable
        change (isHNN_of_avoids h).cosetGraph.Adj ↑(q r.word) ↑(q (r.word * FreeGroup.of e))
        rw [map_mul]
        exact (isHNN_of_avoids h).adj _
      have he : v _ (r.append (.edge i)) = v _ r := by
        apply Subtype.ext
        change (↑(q (r.word * FreeGroup.of i)) : X.Presentation S ⧸ A.subtype.range) = ↑(q r.word)
        rw [map_mul]
        exact QuotientGroup.mk_mul_of_mem _ ⟨⟨_, edge_mem S hi⟩, rfl⟩
      rw [he]
    | reverse p ih =>
      have he : v _ ((r.append p.reverse).append p) = v _ r := by
        apply Subtype.ext
        simp [v, EdgePath.word]
      have ht := (ih (r.append p.reverse)).symm
      rwa [he] at ht
    | append p t ih ik =>
      have he : v _ ((r.append p).append t) = v _ (r.append (p.append t)) := by
        apply Subtype.ext
        simp only [v, EdgePath.word, mul_assoc]
      rw [← he]
      exact (ih r).trans (ik (r.append p))
  have hr (a : W) : Δ.Reachable (v x (.nil x)) a := by
    obtain ⟨y, p, hp⟩ := a.2
    have he : v y ((EdgePath.nil x).append p) = a := by
      apply Subtype.ext
      simpa only [v, q, EdgePath.word, one_mul] using hp
    rw [← he]
    exact hh p _
  exact { nonempty := ⟨v x (.nil x)⟩
          preconnected := fun a b => (hr a).symm.trans (hr b) }

theorem exists_conjugate_path (h : ∀ a ∈ S, e ∉ (X.boundary a).edges)
    (w : X.Path x x) (a : X.edgeSubgroup S e) (hw : IsConj (X.projection S w.word) a.val) :
    ∃ (y : X.V) (p : X.Path x y) (r : X.Path y y), e ∉ r.edges ∧
      X.projection S w.word = X.projection S (p.word * r.word * p.word⁻¹) := by
  let A := X.edgeSubgroup S e
  let q := X.projection S
  let L := X.loops S x
  let T := (isHNN_of_avoids h).treeAction.compHom L.subtype
  let W : Set (X.Presentation S ⧸ A.subtype.range) :=
    {v | ∃ y, ∃ p : X.Path x y, ↑(q p.word) = v}
  have hs : ∀ (g : L) (v : T.V), v ∈ W → g • v ∈ W := by
    rintro ⟨g, r, rfl⟩ _ ⟨y, p, rfl⟩
    refine ⟨y, r.append p, ?_⟩
    rw [EdgePath.word, map_mul]
    rfl
  obtain ⟨g, hg⟩ := isConj_iff.mp hw.symm
  let b : L := ⟨q w.word, w, rfl⟩
  let o : T.V := (↑g : X.Presentation S ⧸ A.subtype.range)
  have hb : b ∈ stabilizer L o := by
    rw [mem_stabilizer_iff]
    change (↑(q w.word * g) : X.Presentation S ⧸ A.subtype.range) = ↑g
    change g * a.val * g⁻¹ = q w.word at hg
    rw [← hg, inv_mul_cancel_right]
    exact QuotientGroup.mk_mul_of_mem _ ⟨a, rfl⟩
  obtain ⟨v, ⟨y, p, hp⟩, hv⟩ :=
    T.exists_stabilizer_le_subtree (W := W) hs (reachable_cosets h x) o
  have he := mem_stabilizer_iff.mp (hv hb)
  rw [← hp] at he
  change (↑(q w.word * q p.word) : X.Presentation S ⧸ A.subtype.range) = ↑(q p.word) at he
  let u := (p.reverse.append w).append p
  have hu : q u.word ∈ A := by
    have hm := QuotientGroup.eq.mp he.symm
    rw [Subgroup.range_subtype] at hm
    simpa only [u, EdgePath.word, map_mul, map_inv, mul_assoc] using hm
  obtain ⟨r, hr, hq⟩ := exists_path_avoiding h u hu
  refine ⟨y, p, r, hr, ?_⟩
  rw [map_mul, map_mul, map_inv, hq]
  simp [u, EdgePath.word, mul_assoc]

end B0192.PolygonalComplex

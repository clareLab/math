module

public import B0192.Tree.GroupPushout
public import B0192.Tree.OrbitCharacter

public section

namespace B0192

open SimpleGraph

universe u

variable {G : Type u} [Group G] {L R : Subgroup G}

theorem finite_right_cosets_of_tree [Finite (G ⧸ L)] (ht : (cosetGraph L R).IsTree)
    (b : G) (hb : b ∈ R) (hn : b ∉ L) : Finite (G ⧸ R) := by
  let f (x : G ⧸ R) : (G ⧸ L) × (G ⧸ L) := (↑x.out, ↑(x.out * b))
  have ha (x : G ⧸ R) : (cosetGraph L R).Adj (.inl (f x).1) (.inr x) ∧
      (cosetGraph L R).Adj (.inl (f x).2) (.inr x) ∧ (f x).1 ≠ (f x).2 := by
    refine ⟨⟨x.out, Or.inl ⟨rfl, ?_⟩⟩, ⟨x.out * b, Or.inl ⟨rfl, ?_⟩⟩, ?_⟩
    · exact congrArg Sum.inr (Quotient.out_eq x).symm
    · unfold rightVertex
      rw [QuotientGroup.mk_mul_of_mem _ hb]
      exact congrArg Sum.inr (Quotient.out_eq x).symm
    intro he
    have hm : x.out⁻¹ * (x.out * b) ∈ L := QuotientGroup.eq.mp he
    exact hn (by simpa using hm)
  refine Finite.of_injective f ?_
  intro x y he
  obtain ⟨hx, hx', hne⟩ := ha x
  obtain ⟨hy, hy', _⟩ := ha y
  rw [← he] at hy hy'
  by_contra hxy
  have h := isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic hx
  rw [isBridge_iff] at h
  apply h
  refine ⟨.cons (deleteEdges_adj.mpr ⟨hy, ?_⟩) (.cons (deleteEdges_adj.mpr ⟨hy'.symm, ?_⟩)
    (.cons (deleteEdges_adj.mpr ⟨hx', ?_⟩) .nil))⟩ <;>
    simp [Ne.symm hxy, Ne.symm hne]

theorem infinite_left_cosets_of_tree (ht : (cosetGraph L R).IsTree)
    (a b : G) (ha : a ∈ L) (hb : b ∈ R) (h₁ : a ∉ R) (h₂ : b ∉ L) :
    L.index = 0 := by
  classical
  by_contra he
  let _ : L.FiniteIndex := ⟨he⟩
  let _ : Finite (G ⧸ R) := finite_right_cosets_of_tree ht b hb h₂
  let _ : Fintype (CosetVertex L R) := Fintype.ofFinite _
  let _ : Nontrivial (CosetVertex L R) :=
    ⟨leftVertex L R 1, rightVertex L R 1, by simp [leftVertex, rightVertex]⟩
  obtain ⟨x, hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  have hh := degree_eq_one_iff_existsUnique_adj.mp hx
  rcases x with x | x
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have h := cosetGraph_adj L R (g * a)
    rw [show leftVertex L R (g * a) = leftVertex L R g from
      congrArg Sum.inl (QuotientGroup.mk_mul_of_mem _ ha)] at h
    have hm : g⁻¹ * (g * a) ∈ R :=
      QuotientGroup.eq.mp (Sum.inr.inj (hh.unique (cosetGraph_adj L R g) h))
    exact h₁ (by simpa using hm)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  have h := (cosetGraph_adj L R (g * b)).symm
  rw [show rightVertex L R (g * b) = rightVertex L R g from
    congrArg Sum.inr (QuotientGroup.mk_mul_of_mem _ hb)] at h
  have hm : g⁻¹ * (g * b) ∈ L :=
    QuotientGroup.eq.mp (Sum.inl.inj (hh.unique (cosetGraph_adj L R g).symm h))
  exact h₂ (by simpa using hm)

end B0192

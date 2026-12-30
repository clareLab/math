module

public import B0192.Tree.EdgePartition
public import B0192.GraphRing.IncidenceRank

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {V : Type u} [MulAction G V]
  {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} {U : DivRep (X.treeRing T i)}
  {H : Subgroup (⊤ : Subgroup G)}

def IsSupportedOnEdge (H : Subgroup (⊤ : Subgroup G)) (x y z : V) (a : X.subgroupRing H) :
    Prop :=
  ∃ b c, X.IsIncidenceEntry H x y b ∧ X.IsIncidenceEntry H x z c ∧ b + c = a

variable {X} {a b : X.subgroupRing H} {x y z : V}

theorem IsSupportedOnEdge.zero : X.IsSupportedOnEdge H x y z 0 :=
  ⟨0, 0, .zero, .zero, add_zero _⟩

theorem IsSupportedOnEdge.add (ha : X.IsSupportedOnEdge H x y z a)
    (hb : X.IsSupportedOnEdge H x y z b) : X.IsSupportedOnEdge H x y z (a + b) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := ha
  obtain ⟨r, s, hr, hs, rfl⟩ := hb
  exact ⟨_, _, .add hp hr, .add hq hs, add_add_add_comm _ _ _ _⟩

theorem IsSupportedOnEdge.symm (ha : X.IsSupportedOnEdge H x y z a) :
    X.IsSupportedOnEdge H x z y a := by
  obtain ⟨p, q, hp, hq, rfl⟩ := ha
  exact ⟨_, _, hq, hp, add_comm _ _⟩

theorem IsSupportedOnEdge.decompose (ha : X.IsSupportedOnEdge H x y z a) :
    ∃ b c, X.IsIncidenceEntry H x y b ∧ X.IsIncidenceEntry H x z c ∧
      b + c = a ∧ (y = z → c = 0) := by
  obtain ⟨p, q, hp, hq, rfl⟩ := ha
  by_cases h : y = z
  · subst z
    exact ⟨_, _, .add hp hq, .zero, add_zero _, fun _ => rfl⟩
  exact ⟨_, _, hp, hq, rfl, fun e => (h e).elim⟩

variable {μ κ : Type} [Fintype μ] [Fintype κ]

theorem exists_subgroupTwist_of_edge_support (hG : IsLocallyIndicable G)
    (hi : ∀ v, X.IsHughesFree _ (i v)) (hu : U.IsUniversal)
    (hr : IsSylvesterDomain (X.treeRing T i)) (hn : H ≠ ⊥) (hf : H.FG)
    {x : μ → T.V} {y z : κ → T.V} (hy : ∀ b, y b = z b ∨ T.graph.Adj (y b) (z b))
    (A : Matrix μ κ (X.subgroupRing H))
    (ha : ∀ a b, X.IsSupportedOnEdge H (x a) (y b) (z b) (A a b)) :
    let D := X.treeRep T i U
    ∃ χ : H →* Multiplicative ℤ, (∃ h, χ h ≠ 1) ∧
      columnRank (A.map (X.subgroupTwist D χ)) ≤ columnRank (A.map (X.subgroupMap D H)) := by
  classical
  intro D
  obtain ⟨I, hI, ι, hι, e, v, w, t, ht, ht'⟩ := T.exists_edgePartition y z hy
  let _ := Fintype.ofFinite I
  let _ : ∀ j, Fintype (ι j) := fun j => Fintype.ofFinite _
  let s (j : I) (b : ι j) := X.lift ⊤ ⟨t j b, Subgroup.mem_top _⟩
  have he (j : I) (b : ι j) : (X.degree ⊤ (s j b) : G) = t j b := by
    unfold s
    rw [X.degree_lift]
  have hs (a : μ) (b : Σ j, ι j) : X.IsSupportedOnEdge H (x a)
      ((X.degree ⊤ (s b.1 b.2) : G) • v b.1) ((X.degree ⊤ (s b.1 b.2) : G) • w b.1)
      (A a (e b)) := by
    rw [he]
    rcases ht' b.1 b.2 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]; exact ha _ _
    · rw [h₁, h₂]; exact (ha _ _).symm
  choose p q hp hq heq hz using fun a b => (hs a b).decompose
  let P := Matrix.of p
  let Q := Matrix.of q
  have h₀ (j) (h : v j = w j) (a b) : Q a ⟨j, b⟩ = 0 :=
    hz a ⟨j, b⟩ (congrArg (fun y => (X.degree ⊤ (s j b) : G) • y) h)
  obtain ⟨χ, hχ, hl⟩ := exists_subgroupTwist_of_incidence hG hi hu hr hn hf ht
    (P := P) (Q := Q) (x := x) (s := s) (fun a j b => hp a ⟨j, b⟩)
    (fun a j b => hq a ⟨j, b⟩) h₀
  have he' : P + Q = A.submatrix (Equiv.refl μ) e := Matrix.ext heq
  rw [he', ← submatrix_map, ← submatrix_map, columnRank_submatrix, columnRank_submatrix] at hl
  exact ⟨χ, hχ, hl⟩

end B0192.CrossedProduct

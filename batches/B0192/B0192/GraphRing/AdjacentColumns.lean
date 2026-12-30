module

public import B0192.GraphRing.EdgeBound

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {D B : DivRep (X.sub ⊤)}

variable {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))} {U : DivRep (X.treeRing T i)}
  (hi : ∀ v, X.IsHughesFree _ (i v)) (hu : U.IsUniversal)
  (hr : IsSylvesterDomain (X.treeRing T i)) (hd : X.IsHughesFree ⊤ (X.treeRep T i U))
  (B : DivRep (X.sub ⊤)) (hv : ∀ v : T.V, IsLewin (stabilizer G v))
  (hc : ∀ v w : T.V, T.graph.Adj v w → IsLocallyCyclic ↥(stabilizer G v ⊓ stabilizer G w))

include hi hu hr hd hv hc

theorem columnRank_le_of_adjacent_columns {μ κ : Type} [Fintype μ] [Fintype κ]
    {x : μ → T.V} {y z : κ → T.V} (hy : ∀ b, T.graph.Adj (y b) (z b))
    (A : Matrix μ κ (X.subgroupRing ⊤))
    (ha : ∀ a b, X.IsSupportedOnEdge ⊤ (x a) (y b) (z b) (A a b)) :
    columnRank (A.map (X.subgroupMap B ⊤)) ≤
      columnRank (A.map (X.subgroupMap (X.treeRep T i U) ⊤)) := by
  classical
  choose d g hg hg' using fun b => T.exists_orientedEdge (y b) (z b) (hy b)
  let I := Set.range fun b => (d b).1
  let f (b : κ) : I := ⟨_, Set.mem_range_self b⟩
  let ι (j : I) := {b // f b = j}
  let e : (Σ j, ι j) ≃ κ := Equiv.sigmaFiberEquiv f
  let v (j : I) := j.val.val.1
  let w (j : I) := j.val.val.2
  let s (j : I) (b : ι j) := X.lift ⊤ ⟨g b, Subgroup.mem_top _⟩
  have hf : Finite I := Set.finite_range _
  let _ := Fintype.ofFinite I
  have ht : T.IsEdgeTransversal v w := by
    refine ⟨fun j => .inr j.val.2.1, fun j k _ u h => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    have hj : T.edgeRep (v j) (w j) = j.val.val := j.val.2.2
    have hk : T.edgeRep (v k) (w k) = k.val.val := k.val.2.2
    rw [← hj, ← hk, ← T.edgeRep_smul u]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, T.edgeRep_comm]
  have hs (a : μ) (b : Σ j, ι j) : X.IsSupportedOnEdge ⊤ (x a)
      ((X.degree ⊤ (s b.1 b.2) : G) • v b.1) ((X.degree ⊤ (s b.1 b.2) : G) • w b.1)
      (A a (e b)) := by
    rcases b with ⟨j, ⟨b, hb⟩⟩
    subst j
    change X.IsSupportedOnEdge ⊤ (x a) ((X.degree ⊤ (X.lift ⊤ _) : G) • v (f b))
      ((X.degree ⊤ (X.lift ⊤ _) : G) • w (f b)) (A a b)
    rw [X.degree_lift]
    change X.IsSupportedOnEdge ⊤ (x a) (g b • (d b).1.val.1) (g b • (d b).1.val.2) _
    have h := hg b
    have h' := hg' b
    generalize d b = t at h h' ⊢
    rcases t with ⟨p, _ | _⟩
    · change g b • p.val.1 = y b at h
      change g b • p.val.2 = z b at h'
      rw [h, h']; exact ha _ _
    · change g b • p.val.2 = y b at h
      change g b • p.val.1 = z b at h'
      rw [h, h']; exact (ha _ _).symm
  choose p q hp hq he using hs
  have h := columnRank_le_of_edgePartition (s := s) (x := x) (P := Matrix.of p) (Q := Matrix.of q)
    hi hu hr hd B hv ht (fun j => j.val.2.1) (fun j => hc _ _ j.val.2.1)
    (fun a j b => hp a ⟨j, b⟩) (fun a j b => hq a ⟨j, b⟩)
  have he' : Matrix.of p + Matrix.of q = A.submatrix (Equiv.refl μ) e := Matrix.ext he
  rwa [he', ← submatrix_map, ← submatrix_map, columnRank_submatrix, columnRank_submatrix] at h

end B0192.CrossedProduct

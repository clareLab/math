module

public import B0192.GraphRing.FlagRank
public import B0192.CrossedProduct.LocallyCyclicFactorization
public import B0192.Sylvester.SplitRestriction

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] {T : TreeAction G}
  {X : CrossedProduct K G} {D B : DivRep (X.sub ⊤)}

variable {I : Type*} [Fintype I] [DecidableEq I] {ι : I → Type*}
  [∀ j, Fintype (ι j)] {μ : Type*} [Fintype μ] {x : μ → T.V} {v w : I → T.V}
  {E : I → Subgroup (⊤ : Subgroup G)}
  {P Q : Matrix μ (Σ j, ι j) X.R}

theorem columnRank_le_of_incidence (hd : X.IsHughesFree ⊤ D) (B : DivRep (X.sub ⊤))
    (hv : ∀ v : T.V, IsLewin (stabilizer G v))
    (hp : ∀ a j b, IsTransportEntry T X (x a) (v j) (P a ⟨j, b⟩))
    (hq : ∀ a j b, IsTransportEntry T X (x a) (w j) (Q a ⟨j, b⟩))
    (he : ∀ j, E j ≤ stabilizer (⊤ : Subgroup G) (v j))
    (he' : ∀ j, E j ≤ stabilizer (⊤ : Subgroup G) (w j))
    (hc : ∀ j (H : Subgroup (⊤ : Subgroup G)), H ≤ E j → H.FG → IsCyclic H)
    (hs : HasIncidenceRankFormula (X.degree ⊤) (X.unitHom D) E
      (P.map (X.totalMap D) + Q.map (X.totalMap D)) (Q.map (X.totalMap D))) :
    columnRank (P.map (X.totalMap B) + Q.map (X.totalMap B)) ≤
      columnRank (P.map (X.totalMap D) + Q.map (X.totalMap D)) := by
  classical
  obtain ⟨A, ha, hk⟩ := exists_kernel_matrix (P.map (X.totalMap D) + Q.map (X.totalMap D))
  choose n W L Z hl hw hz using fun j =>
    exists_factorization_of_locallyCyclic hd (hc j) (A.submatrix (Sigma.mk j) id)
  let Y (j) := (W j).map (X.subgroupMap D (E j))
  let Y' (j) := (W j).map (X.subgroupMap B (E j))
  let L' (j) := (L j).map (X.subgroupMap B (E j))
  have hl' (j) : L' j * Y' j = 1 := by
    unfold L' Y'
    rw [← Matrix.map_mul, hl, Matrix.map_one _ (map_zero _) (map_one _)]
  refine columnRank_le_of_split_restriction hk Y Z Y' L' hw hl' ?_
    (columnRank_le_of_flags W hd B hv hp hq he he')
  let F (j) := unitClosure (X.degree ⊤) (X.unitHom D) (E j)
  let f (j) := (X.subgroupMap D (E j)).codRestrict (F j) (X.subgroupMap_mem D (E j))
  exact hs A n (fun j => (W j).map (f j)) Z ha hk hw hz

end B0192.CrossedProduct

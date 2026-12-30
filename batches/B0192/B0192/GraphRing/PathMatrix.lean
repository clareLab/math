module

public import B0192.GraphRing.EdgeSupport
public import B0192.Sylvester.SinglePivot

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Matrix

variable {K G V : Type u} [DivisionRing K] [Group G] [MulAction G V]
  {X : CrossedProduct K G} {H : Subgroup (⊤ : Subgroup G)} {v : V}

theorem IsIncidenceEntry.one : X.IsIncidenceEntry H v v 1 := by
  refine .unit 1 (by rw [map_one]; exact H.one_mem) ?_ _ rfl
  rw [map_one, Subgroup.coe_one, one_smul]

theorem IsIncidenceEntry.neg_one : X.IsIncidenceEntry H v v (-1) := by
  refine .unit (X.negOne ⊤) (by rw [X.degree_negOne]; exact H.one_mem) ?_ _ rfl
  rw [X.degree_negOne, Subgroup.coe_one, one_smul]

variable (X) {μ κ : Type} [DecidableEq μ] [DecidableEq κ]

inductive IsPathMatrix (H : Subgroup (⊤ : Subgroup G)) (x : μ → V) (y z : κ → V) :
    ℕ → Matrix μ κ (X.subgroupRing H) → Prop
  | incidence (A : Matrix μ κ (X.subgroupRing H))
      (h : ∀ a b, X.IsSupportedOnEdge H (x a) (y b) (z b) (A a b)) : IsPathMatrix H x y z 0 A
  | add {n A} (h : IsPathMatrix H x y z n A) (a : μ) (b : κ) (v : V)
      (c : X.subgroupRing H) (hc : X.IsIncidenceEntry H (x a) v c) :
      IsPathMatrix H x y z (n + 1) (A + single a b c)

variable {X} {x : μ → V} {y z : κ → V} {n : ℕ} {A : Matrix μ κ (X.subgroupRing H)}

theorem IsPathMatrix.add_supported (ha : X.IsPathMatrix H x y z n A)
    (a : μ) (b : κ) (c : X.subgroupRing H) (hc : X.IsIncidenceEntry H (x a) (y b) c) :
    X.IsPathMatrix H x y z n (A + single a b c) := by
  induction ha with
  | incidence A h =>
    refine .incidence _ fun i j => (h i j).add ?_
    rw [Matrix.single_apply]
    split
    · next he =>
        obtain ⟨rfl, rfl⟩ := he
        exact ⟨_, _, hc, .zero, add_zero _⟩
    · exact .zero
  | add _ i j v d hd ih =>
    rw [add_right_comm]
    exact .add ih i j v d hd

theorem IsPathMatrix.extend (ha : X.IsPathMatrix H x y z n A) (b : κ) (v : V) :
    X.IsPathMatrix H (Sum.elim x (fun _ : Unit => y b)) (Sum.elim y (fun _ : Unit => v))
      (Sum.elim z (fun _ : Unit => y b)) n (fromBlocks A 0 (single () b (-1)) 1) := by
  induction ha with
  | incidence A h =>
    refine .incidence _ ?_
    rintro (i | ⟨⟩) (j | ⟨⟩)
    · exact h i j
    · exact .zero
    · change X.IsSupportedOnEdge H (y b) (y j) (z j) (single () b (-1) () j)
      by_cases hj : b = j
      · subst j
        rw [single_apply_same]
        exact ⟨_, _, .neg_one, .zero, add_zero _⟩
      rw [single_apply, ite_eq_right (fun h => hj h.2)]
      exact .zero
    · change X.IsSupportedOnEdge H (y b) v (y b) ((1 : Matrix Unit Unit (X.subgroupRing H)) () ())
      rw [Matrix.one_apply_eq]
      exact ⟨_, _, .zero, .one, zero_add _⟩
  | @add n A _ i j w d hd ih =>
    have he : fromBlocks (A + single i j d) 0 (single () b (-1)) (1 : Matrix Unit Unit _) =
        fromBlocks A 0 (single () b (-1)) (1 : Matrix Unit Unit _) +
          single (Sum.inl i) (Sum.inl j) d := by
      ext (a | a) (c | c) <;> simp [Matrix.single_apply]
    rw [he]
    exact .add ih (.inl i) (.inl j) w d hd

end B0192.CrossedProduct

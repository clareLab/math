module

public import B0192.Sylvester.DivisionClosure
public import B0192.GraphRing.PathMatrix

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))

def subgroupRingMap (H : Subgroup (⊤ : Subgroup G)) : X.subgroupRing H →+* X.treeRing T i :=
  (X.treeRingOf T i).comp (X.subgroupRing H).subtype

theorem treeRing_eq_divisionClosure (hi : ∀ v, (i v).IsEpic)
    (V : Subring (X.treeRing T i)) (h : Set.range (X.subgroupRingMap T i ⊤) ⊆ V)
    (hv : ∀ a ∈ V, ∀ b : X.treeRing T i, a * b = 1 → b * a = 1 → b ∈ V) :
    V = ⊤ := by
  have hb (a : X.R) : X.treeRingOf T i a ∈ V := by
    have hm : a ∈ X.subgroupRing ⊤ := by
      apply X.sub_mono _ (X.mem_sub_top a)
      intro g hg
      exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
    exact h ⟨⟨a, hm⟩, rfl⟩
  have he (v : T.V) (a : (i v).D) : X.vertexMap T i v a ∈ V := by
    have ha : a ∈ Subfield.closure (Set.range (i v).map) := by
      rw [hi v]; exact Subfield.mem_top _
    induction ha using Subfield.closure_induction with
    | mem a h => obtain ⟨s, rfl⟩ := h; rw [X.vertexMap_apply]; exact hb _
    | one => rw [map_one]; exact V.one_mem
    | add a b _ _ ha hb => rw [map_add]; exact V.add_mem ha hb
    | mul a b _ _ ha hb => rw [map_mul]; exact V.mul_mem ha hb
    | neg a _ ha => rw [map_neg]; exact V.neg_mem ha
    | inv a _ ha =>
      by_cases h : a = 0
      · rw [h, inv_zero, map_zero]; exact V.zero_mem
      exact hv _ ha _ (by rw [← map_mul, mul_inv_cancel₀ h, map_one])
        (by rw [← map_mul, inv_mul_cancel₀ h, map_one])
  exact eq_top_iff.mpr fun a _ => X.treeRing_induction T i hb he
    (fun _ _ => V.add_mem) (fun _ _ => V.mul_mem) a

theorem isSylvesterDomain_treeRing_of_nullity (hi : ∀ v, (i v).IsEpic)
    (h : ∀ {P : Prop}, (P → SplitRankCondition (X.treeRing T i)) →
      ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
        (A : Matrix α β (X.subgroupRing ⊤)), NullityBound P (A.map (X.subgroupRingMap T i ⊤))) :
    IsSylvesterDomain (X.treeRing T i) := by
  let f := X.subgroupRingMap T i ⊤
  refine isSylvesterDomain_of_divisionClosure (Set.range f) ⟨0, map_zero _⟩ ⟨1, map_one _⟩
    ?_ (X.treeRing_eq_divisionClosure T i hi) ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨-a, map_neg _ _⟩
  · intro P hp α β _ _ _ _ A ha
    choose b hb using ha
    have he : A = (Matrix.of b).map f := Matrix.ext fun i j => (hb i j).symm
    rw [he]
    exact h hp _

end B0192.CrossedProduct

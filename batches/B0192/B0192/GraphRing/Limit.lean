module

public import B0192.GraphRing.Approximation

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Filter MulAction Matrix

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {J : Type u} {l : Filter J} (H : J → Subgroup G) (hh : ∀ g, ∀ᶠ j in l, g ∈ H j)
  (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
  (hi : ∀ v, (i v).IsEpic)

include hh hi

theorem exists_treeRing_approximation :
    ∃ (q : X.treeRing T i →+* ReducedProduct l (fun j => X.restrictedTreeRing T i (H j)))
      (p : ∀ j, X.restrictedTreeRing T i (H j) →+* X.treeRing T i),
      (∀ x, reducedProductMap l _ p (q x) = reducedDiagonal (R := X.treeRing T i) l x) ∧
      ∀ x, q (X.treeRingOf T i x) = reducedMap l _
        (partialMap _ (fun j => X.sub (H j)) (fun j => X.restrictedTreeMap T i (H j)) x) := by
  obtain ⟨q, hq⟩ := X.exists_reduced_treeRingHom H hh T i hi
  choose p hp using fun j => (X.existsUnique_restrictTreeRingHom (H j) T i).exists
  refine ⟨q, p, ?_, hq⟩
  suffices he : (reducedProductMap l _ p).comp q = reducedDiagonal l from
    fun x => DFunLike.congr_fun he x
  apply X.treeRing_ext T i hi
  intro x
  rw [RingHom.comp_apply, hq, reducedProductMap_eq]
  filter_upwards [X.eventually_mem_sub H hh x] with j hj
  exact (congrArg (p j) (partialMap_apply _ (fun j => X.sub (H j))
    (fun j => X.restrictedTreeMap T i (H j)) x j hj)).trans (hp j ⟨x, hj⟩)

theorem isSylvesterDomain_treeRing_of_eventually [l.NeBot]
    (hs : ∀ᶠ j in l, IsSylvesterDomain (X.restrictedTreeRing T i (H j))) :
    IsSylvesterDomain (X.treeRing T i) := by
  obtain ⟨q, p, hf, _⟩ := X.exists_treeRing_approximation H hh T i hi
  exact isSylvesterDomain_of_reducedProduct q p hf hs

theorem eventually_innerRank_restrictedTreeMap {M : Subgroup G}
    {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β (X.sub M)) :
    ∀ᶠ j in l, ∀ h : M ≤ H j,
      innerRank (A.map ((X.restrictedTreeMap T i (H j)).comp
        (Subring.inclusion (X.sub_mono h)))) =
      innerRank (A.map ((X.treeRingOf T i).comp (X.sub M).subtype)) := by
  obtain ⟨q, p, hf, hq⟩ := X.exists_treeRing_approximation H hh T i hi
  let S := fun j => X.restrictedTreeRing T i (H j)
  let b := fun j => X.restrictedTreeMap T i (H j)
  let a := (X.treeRingOf T i).comp (X.sub M).subtype
  let B : Matrix α β (∀ j, S j) := Matrix.of fun x y =>
    partialMap S (fun j => X.sub (H j)) b (A x y).val
  have he : B.map (reducedMap l S) = (A.map a).map q := by
    ext x y : 1
    exact (hq (A x y).val).symm
  filter_upwards [eventually_innerRank_eq q p hf he] with j hj h
  have hm : B.map (Pi.evalRingHom S j) =
      A.map ((b j).comp (Subring.inclusion (X.sub_mono h))) := by
    ext x y : 1
    exact partialMap_apply S (fun j => X.sub (H j)) b _ j (X.sub_mono h (A x y).2)
  rw [hm] at hj
  exact hj

end B0192.CrossedProduct

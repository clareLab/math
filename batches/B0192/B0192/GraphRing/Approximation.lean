module

public import B0192.GraphRing.Restriction
public import B0192.Sylvester.Approximation

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Filter MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {J : Type u} {l : Filter J} (H : J → Subgroup G) (hh : ∀ g, ∀ᶠ j in l, g ∈ H j)

include hh in
theorem eventually_mem_sub (x : X.R) : ∀ᶠ j in l, x ∈ X.sub (H j) := by
  obtain ⟨f, rfl⟩ := X.bijective.2 x
  have he : ∀ᶠ j in l, ∀ g : f.support, (g : G) ∈ H j := eventually_all.mpr fun g => hh g
  filter_upwards [he] with j hj
  exact sum_mem fun g hg => mul_mem (X.coeff_mem_sub _ _) (X.unit_mem_sub (hj ⟨g, hg⟩))

variable (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))

abbrev restrictedTreeRing (N : Subgroup G) :=
  (X.restrict N).treeRing (T.restrict N) (X.restrictVertex N T i)

abbrev restrictedTreeMap (N : Subgroup G) :=
  (X.restrict N).treeRingOf (T.restrict N) (X.restrictVertex N T i)

abbrev restrictedField (v : T.V) (N : Subgroup G) :=
  X.coefficientField (i v) ((stabilizer N v).map N.subtype)

include hh in
theorem eventually_mem_vertex_sub (v : T.V) (s : X.sub (stabilizer G v)) :
    ∀ᶠ j in l, (s : X.R) ∈ X.sub ((stabilizer (H j) v).map (H j).subtype) := by
  obtain ⟨f, hf⟩ := X.sub_subset_termSet _ s.2
  have he : ∀ᶠ j in l, ∀ g : f.support, (g.val : G) ∈ H j :=
    eventually_all.mpr fun g => hh g.val
  filter_upwards [he] with j hj
  rw [← hf]
  exact sum_mem fun g hg => mul_mem (X.coeff_mem_sub _ _)
    (X.unit_mem_sub ⟨⟨g, hj ⟨g, hg⟩⟩, g.2, rfl⟩)

include hh in
theorem eventually_mem_restrictedField (hi : ∀ v, (i v).IsEpic) (v : T.V) (a : (i v).D) :
    ∀ᶠ j in l, a ∈ X.restrictedField T i v (H j) := by
  have ha : a ∈ Subfield.closure (Set.range (i v).map) := by rw [hi v]; exact Subfield.mem_top _
  induction ha using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    filter_upwards [X.eventually_mem_vertex_sub H hh T v s] with j hj
    exact Subfield.subset_closure ⟨s, hj, rfl⟩
  | one => exact Eventually.of_forall fun j => one_mem _
  | add _ _ _ _ h h' => exact (h.and h').mono fun _ he => add_mem he.1 he.2
  | neg _ _ h => exact h.mono fun _ he => neg_mem he
  | mul _ _ _ _ h h' => exact (h.and h').mono fun _ he => mul_mem he.1 he.2
  | inv _ _ h => exact h.mono fun _ he => inv_mem he

include hh in
theorem exists_reduced_treeRingHom (hi : ∀ v, (i v).IsEpic) :
    ∃ q : X.treeRing T i →+* ReducedProduct l (fun j => X.restrictedTreeRing T i (H j)),
      ∀ x, q (X.treeRingOf T i x) = reducedMap l _
        (partialMap _ (fun j => X.sub (H j)) (fun j => X.restrictedTreeMap T i (H j)) x) := by
  let S := fun j => X.restrictedTreeRing T i (H j)
  let A := fun j => X.sub (H j)
  let B := fun v j => (X.restrictedField T i v (H j)).toSubring
  let b := fun j => X.restrictedTreeMap T i (H j)
  let p : ∀ v j, B v j →+* S j := fun v j =>
    (X.restrict (H j)).vertexMap (T.restrict (H j)) (X.restrictVertex (H j) T i) v
  let f := reducedHom l S A b (X.eventually_mem_sub H hh)
  let g := fun v => reducedHom l S (B v) (p v) (X.eventually_mem_restrictedField H hh T i hi v)
  suffices hp : ∀ v (s : X.sub (stabilizer G v)), g v ((i v).map s) = f s.val by
    obtain ⟨q, hq, -⟩ := X.existsUnique_treeRingHom f g hp hi
    exact ⟨q, hq⟩
  intro v s
  apply (reducedMap_eq l S (x := partialMap S (B v) (p v) ((i v).map s))
    (y := partialMap S A b s.val)).mpr
  filter_upwards [X.eventually_mem_vertex_sub H hh T v s, X.eventually_mem_sub H hh s.val]
    with j hj hs
  have ha : (i v).map s ∈ B v j := Subfield.subset_closure ⟨s, hj, rfl⟩
  rw [partialMap_apply S (B v) (p v) _ j ha, partialMap_apply S A b _ j hs]
  let t : X.sub (H j) := ⟨s, hs⟩
  exact (X.restrict (H j)).vertexMap_apply (T.restrict (H j)) (X.restrictVertex (H j) T i) v
    ⟨t, (X.mem_restrict_sub_iff (H j) (stabilizer (H j) v) t).mpr hj⟩

end B0192.CrossedProduct

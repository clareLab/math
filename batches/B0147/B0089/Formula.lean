module

public import B0089.Statements.Main
public import B0009.ResolutionCurve
public import B0009.PathAssignment

@[expose] public section

namespace B0089

open B0009 B0009.Statements B0009.Resolution B0009.Pebbling B0009.Pebbling.XorPebbling
  B0009.Pebbling.Repeated B0009.Pebbling.Repeated.Bounds B0009.Pebbling.Repeated.Downloads
  Finset

variable {r n : Nat}

theorem update_eq_toggle (x : Assignment) (c : Nat) :
    Function.update x c (!x c) = toggle x c := by
  funext i
  by_cases h : i = c
  · subst h
    simp [toggle]
  · simp [toggle, h]

theorem axiomAt_low (hr : 0 < r) (hn : 0 < n) (i y : Nat) :
    axiomAt (shape r n hr hn).graph (low i y) =
      Statements.pebblingClause (Statements.chainVertex i y)
        (Statements.chainPredecessor i y) := by
  change insert (low i y, true)
    (((shape r n hr hn).parents (low i y)).image fun u => (u, false)) = _
  rw [Shape.parents_low]
  unfold Statements.pebblingClause Statements.chainPredecessor
  split_ifs <;> rfl

theorem axiomAt_high (hr : 0 < r) (hn : 0 < n) (j i : Nat) :
    axiomAt (shape r n hr hn).graph (high j i) =
      Statements.pebblingClause (Statements.pathVertex j i)
        (insert (Statements.chainVertex i (n - 1)) (Statements.pathPredecessor r j i)) := by
  change insert (high j i, true)
    (((shape r n hr hn).parents (high j i)).image fun u => (u, false)) = _
  rw [Shape.parents_high]
  unfold Statements.pebblingClause Statements.pathPredecessor Shape.prior Shape.anchor
    Shape.last
  split_ifs <;> rfl

theorem image_product_eq {tag n : Nat} {I : Finset Nat} {f : Nat → Clause}
    {g : Nat × Nat → Clause} (h : ∀ i y, g (i, y) = f (node tag i y)) :
    (I ×ˢ range n).image g = (rectangle tag I n).image f := by
  ext C
  constructor
  · intro hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
    obtain ⟨hi, hy⟩ := mem_product.mp hq
    exact mem_image.mpr ⟨node tag q.1 q.2,
      mem_rectangle.mpr ⟨q.1, hi, q.2, mem_range.mp hy, rfl⟩, (h q.1 q.2).symm⟩
  · intro hc
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hc
    obtain ⟨i, hi, y, hy, rfl⟩ := mem_rectangle.mp hv
    exact mem_image.mpr ⟨(i, y), mem_product.mpr ⟨hi, mem_range.mpr hy⟩, h i y⟩

theorem repeatedPebblingFormula_eq (hr : 0 < r) (hn : 0 < n) :
    Statements.repeatedPebblingFormula r n = formula (shape r n hr hn).graph := by
  have hv : (shape r n hr hn).graph.vertices =
      rectangle 0 (range r) n ∪ rectangle 1 (range n) r := rfl
  unfold Statements.repeatedPebblingFormula formula
  rw [hv, image_union]
  refine congrArg (insert _) ?_
  exact congrArg₂ (fun S T : Finset Clause => S ∪ T)
    (image_product_eq fun i y => (axiomAt_low hr hn i y).symm)
    (image_product_eq fun j i => (axiomAt_high hr hn j i).symm)

theorem xorSubstitution_eq (k : Nat) (F : BlockCNF) :
    Statements.xorSubstitution k F = xorSubstitute F (bits k) := by
  unfold Statements.xorSubstitution xorSubstitute expansion
  refine biUnion_congr rfl fun A _ => ?_
  ext C
  simp only [mem_image, mem_filter, mem_powerset, Sat, not_exists, not_and]
  rfl

theorem substitutedPebblingFormula_eq (k : Nat) (hr : 0 < r) (hn : 0 < n) :
    Statements.substitutedPebblingFormula k r n = problem (shape r n hr hn).graph k := by
  unfold Statements.substitutedPebblingFormula problem
  rw [xorSubstitution_eq, repeatedPebblingFormula_eq hr hn]

theorem essential_of_mem_blocks {D : Family} {read : SubstFn} {J : Finset Nat} {b : Nat}
    (hb : b ∈ blocks (projection D read J)) :
    ∃ a, Models D a ∧
      ¬ Realizable D read J (fun i => if i = b then !read i a else read i a) := by
  by_contra! h
  apply projection_precise.essential (fun _ hc => (mem_projection.mp hc).2.1) b hb
  intro a ha
  obtain ⟨x, hx, eq⟩ := h a ha
  exact ⟨x, hx, fun i hi => eq i (projected_blocks hi)⟩

theorem sensitive_of_mem_boundary {p : Shape} {k v : Nat} {D : Family}
    (mem : v ∈ boundary p k D) : Statements.Sensitive D k v := by
  obtain ⟨x, model, no⟩ := essential_of_mem_blocks mem
  refine ⟨x, model, ?_⟩
  intro c hc ok
  rw [update_eq_toggle] at ok
  apply no
  refine ⟨_, ok, ?_⟩
  intro q hq
  by_cases same : q = v
  · subst q
    simpa [xorSubst] using parity_toggle (bits k v) x hc
  simp only [ite_eq_right same]
  apply parity_local
  intro e he
  have ne : e ≠ c := fun eq => disjoint_left.mp (XorBlocks.rows_apart same (k+1) (k+1))
    he (eq ▸ hc)
  simp [toggle, ne]

end B0089

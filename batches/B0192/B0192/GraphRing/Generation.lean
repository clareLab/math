module

public import B0192.CrossedProduct.Restrict

@[expose] public section

namespace B0192

universe u

theorem DivRep.IsEpic.ringHom_ext {R : Type u} [Ring R] {i : DivRep R}
    (hi : i.IsEpic) {S : Type*} [Ring S] {f g : i.D →+* S}
    (h : ∀ x, f (i.map x) = g (i.map x)) : f = g := by
  refine RingHom.ext fun x => ?_
  have hx : x ∈ Subfield.closure (Set.range i.map) := by
    rw [hi]
    exact Subfield.mem_top _
  induction hx using Subfield.closure_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact h a
  | one => rw [map_one, map_one]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | neg x _ hx => rw [map_neg, map_neg, hx]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv x _ hx =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero, map_zero, map_zero]
    have h1 : g x * g x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    rw [← mul_one (f x⁻¹), ← h1, ← mul_assoc, ← hx, ← map_mul, inv_mul_cancel₀ h0,
      map_one, one_mul]

namespace CrossedProduct

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  (T : TreeAction G) (i : ∀ v : T.V, DivRep (X.sub (MulAction.stabilizer G v)))

theorem mem_sub_top (x : X.R) : x ∈ X.sub ⊤ := by
  obtain ⟨f, rfl⟩ := X.bijective.2 x
  exact sum_mem fun g _ => mul_mem (X.coeff_mem_sub _ _) (X.unit_mem_sub (Subgroup.mem_top g))

def vertexMap (v : T.V) : (i v).D →+* X.treeRing T i where
  toFun a := RingQuot.mkRingHom (X.TreeRel T i) (FreeAlgebra.ι ℤ (.inr ⟨v, a⟩))
  map_zero' := (RingQuot.mkRingHom_rel (TreeRel.vertexZero v)).trans (map_zero _)
  map_one' := (RingQuot.mkRingHom_rel (TreeRel.vertexOne v)).trans (map_one _)
  map_add' a b := (RingQuot.mkRingHom_rel (TreeRel.vertexAdd v a b)).trans (map_add _ _ _)
  map_mul' a b := (RingQuot.mkRingHom_rel (TreeRel.vertexMul v a b)).trans (map_mul _ _ _)

theorem vertexMap_apply (v : T.V) (s : X.sub (MulAction.stabilizer G v)) :
    X.vertexMap T i v ((i v).map s) = X.treeRingOf T i s :=
  RingQuot.mkRingHom_rel (TreeRel.restrict v s)

theorem treeRing_induction {motive : X.treeRing T i → Prop}
    (base : ∀ x, motive (X.treeRingOf T i x)) (vertex : ∀ v a, motive (X.vertexMap T i v a))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x y, motive x → motive y → motive (x * y)) (x : X.treeRing T i) : motive x := by
  obtain ⟨z, rfl⟩ := RingQuot.mkRingHom_surjective (X.TreeRel T i) x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
    have h : RingQuot.mkRingHom (X.TreeRel T i)
        (algebraMap ℤ (FreeAlgebra ℤ (X.TreeGenerator T i)) r) = X.treeRingOf T i (r : X.R) := by
      simp only [eq_intCast, map_intCast]
      rfl
    rw [h]
    exact base _
  | grade1 a =>
    rcases a with a | ⟨v, a⟩
    · exact base a
    · exact vertex v a
  | mul a b ha hb => rw [map_mul]; exact mul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add _ _ ha hb

theorem treeRing_ext (hi : ∀ v, (i v).IsEpic) {S : Type*} [Ring S]
    {f g : X.treeRing T i →+* S}
    (h : ∀ x, f (X.treeRingOf T i x) = g (X.treeRingOf T i x)) : f = g := by
  refine RingHom.ext fun x => ?_
  induction x using X.treeRing_induction T i with
  | base x => exact h x
  | vertex v a =>
    have he : f.comp (X.vertexMap T i v) = g.comp (X.vertexMap T i v) :=
      (hi v).ringHom_ext fun s => by
        rw [RingHom.comp_apply, RingHom.comp_apply, vertexMap_apply, h]
    exact DFunLike.congr_fun he a
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy]

theorem isEpic_treeRep (hi : ∀ v, (i v).IsEpic) {U : DivRep (X.treeRing T i)}
    (hU : U.IsEpic) : (X.treeRep T i U).IsEpic := by
  let F : Subfield U.D := Subfield.closure (Set.range (X.treeRep T i U).map)
  have hb : ∀ x, U.map (X.treeRingOf T i x) ∈ F := fun x =>
    Subfield.subset_closure ⟨⟨x, X.mem_sub_top x⟩, rfl⟩
  have hh : Subfield.closure (Set.range U.map) ≤ F := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨x, rfl⟩
    induction x using X.treeRing_induction T i with
    | base x => exact hb x
    | vertex v a =>
      have hle : Subfield.closure (Set.range (i v).map) ≤
          F.comap (U.map.comp (X.vertexMap T i v)) := by
        refine Subfield.closure_le.2 ?_
        rintro _ ⟨s, rfl⟩
        change U.map (X.vertexMap T i v ((i v).map s)) ∈ F
        rw [vertexMap_apply]
        exact hb _
      rw [hi v] at hle
      exact hle (Subfield.mem_top a)
    | add x y hx hy => rw [map_add]; exact F.add_mem hx hy
    | mul x y hx hy => rw [map_mul]; exact F.mul_mem hx hy
  exact eq_top_iff.2 (hU.symm.trans_le hh)

end CrossedProduct

end B0192

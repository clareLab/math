module

public import B0192.CrossedProduct.Potential
public import B0192.Tree.EquivariantPotential
public import B0192.GraphRing.UniversalProperty

public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {T : TreeAction G} {i : ∀ v : T.V, DivRep (X.sub (stabilizer G v))}
  {S : Type*} [Ring S] (f : X.treeRing T i →+* S)

theorem exists_treeRing_derivation (hi : ∀ v, (i v).IsEpic) (p : T.V → S)
    (hp : let g := f.comp (X.treeRingOf T i)
      ∀ (u : X.homogeneousUnits ⊤) (x y : T.V),
        p ((X.degree ⊤ u : G) • x) * g (X.homogeneousValue u) - g (X.homogeneousValue u) * p x =
        p ((X.degree ⊤ u : G) • y) * g (X.homogeneousValue u) - g (X.homogeneousValue u) * p y) :
    ∃ δ : X.treeRing T i →+ S,
      (∀ a b, δ (a * b) = δ a * f b + f a * δ b) ∧
      (∀ v a, δ (X.vertexMap T i v a) =
        p v * f (X.vertexMap T i v a) - f (X.vertexMap T i v a) * p v) ∧
      ∀ (u : X.homogeneousUnits ⊤) (x : T.V),
        let a := X.treeRingOf T i (X.homogeneousValue u)
        δ a = p ((X.degree ⊤ u : G) • x) * f a - f a * p x := by
  have : Nonempty T.V := T.isTree.connected.nonempty
  let g := f.comp (X.treeRingOf T i)
  obtain ⟨l, hl, hl'⟩ := X.exists_potential_hom g p hp
  let m (v : T.V) := f.comp (X.vertexMap T i v)
  let k (v : T.V) : (i v).D →+* TrivSqZeroExt S S :=
    { toFun := fun a => (m v a, p v * m v a - m v a * p v)
      map_zero' := TrivSqZeroExt.ext (map_zero _) (by
        change p v * m v 0 - m v 0 * p v = 0
        simp)
      map_one' := TrivSqZeroExt.ext (map_one _) (by
        change p v * m v 1 - m v 1 * p v = 0
        simp)
      map_add' := fun a b => TrivSqZeroExt.ext (map_add _ _ _) (by
        change p v * m v (a + b) - m v (a + b) * p v =
          (p v * m v a - m v a * p v) + (p v * m v b - m v b * p v)
        rw [map_add, mul_add, add_mul]
        abel)
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul _ _ _) (by
        change p v * m v (a * b) - m v (a * b) * p v =
          m v a * (p v * m v b - m v b * p v) + (p v * m v a - m v a * p v) * m v b
        simp only [map_mul, mul_sub, sub_mul, mul_assoc]
        abel) }
  have hk (v : T.V) (a : X.sub (stabilizer G v)) : k v ((i v).map a) = l a.val := by
    have he : m v ((i v).map a) = g a := by
      unfold m g
      rw [RingHom.comp_apply, X.vertexMap_apply, RingHom.comp_apply]
    refine TrivSqZeroExt.ext (he.trans (hl _).symm) ?_
    change p v * m v ((i v).map a) - m v ((i v).map a) * p v = _
    rw [he, hl' _ v, X.potentialSum_stabilizer]
  obtain ⟨q, hq, -⟩ := X.existsUnique_treeRingHom l k hk hi
  have hqv (v : T.V) : q.comp (X.vertexMap T i v) = k v := by
    apply (hi v).ringHom_ext
    intro a
    rw [RingHom.comp_apply, X.vertexMap_apply, hq, hk]
  have hfst (z : X.treeRing T i) : (q z).fst = f z := by
    induction z using X.treeRing_induction T i with
    | base a => rw [hq, hl]; rfl
    | vertex v a => exact congrArg TrivSqZeroExt.fst (DFunLike.congr_fun (hqv v) a)
    | add a b ha hb => rw [map_add, TrivSqZeroExt.fst_add, ha, hb, map_add]
    | mul a b ha hb => rw [map_mul, TrivSqZeroExt.fst_mul, ha, hb, map_mul]
  let δ : X.treeRing T i →+ S := AddMonoidHom.mk' (fun z => (q z).snd)
    fun a b => by rw [map_add, TrivSqZeroExt.snd_add]
  refine ⟨δ, fun a b => ?_, fun v a => ?_, fun u x => ?_⟩
  · change (q (a * b)).snd = (q a).snd * f b + f a * (q b).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, add_comm]
    rfl
  · exact congrArg TrivSqZeroExt.snd (DFunLike.congr_fun (hqv v) a)
  · change (q (X.treeRingOf T i (X.homogeneousValue u))).snd = _
    rw [hq, hl' _ x, X.homogeneousValue_eq, X.potentialSum_term]
    rfl

end B0192.CrossedProduct

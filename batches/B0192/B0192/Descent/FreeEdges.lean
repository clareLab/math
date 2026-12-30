module

public import B0192.Tree.VertexRetraction
public import B0192.Descent.LocalCombination
public import B0192.Tree.FiniteQuotient

@[expose] public section

namespace B0192

open MulAction

universe u

variable {G A : Type u} [Group G] [Group A] {T : TreeAction G}

def IsVirtuallyLocallyIndicable (G : Type u) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ IsLocallyIndicable N

theorem IsVirtuallyLocallyIndicable.of_injective (h : IsVirtuallyLocallyIndicable G)
    (f : A →* G) (hf : Function.Injective f) : IsVirtuallyLocallyIndicable A := by
  obtain ⟨N, hn, hi, hl⟩ := h
  let B := N.comap f
  let g := (f.comp B.subtype).codRestrict N (fun x => x.2)
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))
  exact ⟨B, inferInstance, inferInstance, isLocallyIndicable_of_injective g hg hl⟩

namespace TreeAction

theorem FreeOnEdges.virtuallyLocallyIndicable (ht : T.FreeOnEdges)
    (hv : ∀ v : T.V, IsVirtuallyLocallyIndicable (stabilizer G v))
    (F : Finset T.V) (hF : ∀ v, ∃ g : G, g • v ∈ F) : IsVirtuallyLocallyIndicable G := by
  choose L hn hi hl using hv
  choose r hr using ht.exists_retraction
  let N := ⨅ x : F, (L x.val).comap (r x.val)
  have hN : N.Normal := Subgroup.normal_iInf_normal (fun x => by
    have := hn x.val
    infer_instance)
  have hI : N.FiniteIndex := Subgroup.finiteIndex_iInf (fun x => by
    have := hi x.val
    infer_instance)
  refine ⟨N, hN, hI, locallyCyclicCombination N (T.restrict N) ?_ ?_⟩
  · intro v
    change T.V at v
    change IsLocallyIndicable (stabilizer N v)
    obtain ⟨g, hg⟩ := hF v
    let x := g • v
    let B := stabilizer N v
    let f := (MulAut.conj g).toMonoidHom.comp (N.subtype.comp B.subtype)
    have hf : Function.Injective f :=
      (MulAut.conj g).injective.comp (N.subtype_injective.comp B.subtype_injective)
    have hm (b : B) : f b ∈ stabilizer G x := by
      change (g * b.val.val * g⁻¹) • (g • v) = g • v
      rw [mul_smul, inv_smul_smul, mul_smul, show b.val.val • v = v from b.2]
    let t := f.codRestrict (stabilizer G x) hm
    have hmem (b : B) : t b ∈ L x := by
      have hb : f b ∈ N := Subgroup.Normal.conj_mem _ b.val.2 g
      have hh : r x (f b) ∈ L x := (Subgroup.mem_iInf.mp hb) ⟨x, hg⟩
      exact hr x (t b) ▸ hh
    let d := t.codRestrict (L x) hmem
    have hd : Function.Injective d := fun _ _ h => hf
      (congrArg (fun z : L x => z.val.val) h)
    exact isLocallyIndicable_of_injective d hd (hl x)
  intro x y h
  let B := stabilizer N x ⊓ stabilizer N y
  have he (b : B) : b = 1 := Subtype.ext (Subtype.ext (ht _ _ h b.val.val b.2.1 b.2.2))
  have : Subsingleton B := ⟨fun a b => (he a).trans (he b).symm⟩
  exact isLocallyCyclic_of_subsingleton _

theorem FreeOnEdges.virtuallyLocallyIndicable_of_fg [IsMulFG G] (ht : T.FreeOnEdges)
    (hv : ∀ v : T.V, IsVirtuallyLocallyIndicable (stabilizer G v)) :
    IsVirtuallyLocallyIndicable G := by
  obtain ⟨W, hw, hc, F, hF, _⟩ := T.exists_subtree_hasFiniteQuotient
  let U := T.subtree W hw hc
  have hu : U.FreeOnEdges := by
    intro x y h a hx hy
    exact ht _ _ ((T.subtree_adj_iff _ _).mp h) a
      (congrArg Subtype.val hx) (congrArg Subtype.val hy)
  refine hu.virtuallyLocallyIndicable ?_ F hF
  intro x
  have he : stabilizer G x = stabilizer G (T.ofSubtree x : T.V) :=
    SetLike.ext fun g => T.mem_stabilizer_subtree_iff x g
  rw [he]
  exact hv _

theorem FreeOnEdges.hasUniqueLinnell {K : Type u} [DivisionRing K] (ht : T.FreeOnEdges)
    (hg : IsTorsionFreeGroup G) (hv : ∀ v : T.V, IsVirtuallyLocallyIndicable (stabilizer G v))
    (X : CrossedProduct K G) (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
    (hi : ∀ v, X.IsLinnell _ (i v)) : X.HasUniqueLinnell := by
  apply X.hasUniqueLinnell_of_locally_virtually_indicable hg _ T i hi
  intro M hm
  let _ : IsMulFG M := hm
  apply (ht.comp M.subtype M.subtype_injective).virtuallyLocallyIndicable_of_fg
  intro x
  exact (hv x).of_injective (stabilizerInclusion T M x) (stabilizerInclusion_injective T M x)


end TreeAction

end B0192

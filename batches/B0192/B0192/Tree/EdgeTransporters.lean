module

public import B0192.Tree.HeightInterval
public import Mathlib.Data.Set.Card

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {P A : Type u} [Group P] [Group A] (T : TreeAction P)

def translateEdge (a : P) := Sym2.map (T.smulHom a)

theorem translateEdge_one (e : Sym2 T.V) : T.translateEdge 1 e = e := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change s((1 : P) • x, (1 : P) • y) = _
    rw [one_smul, one_smul]

theorem translateEdge_mul (a b : P) (e : Sym2 T.V) :
    T.translateEdge (a * b) e = T.translateEdge a (T.translateEdge b e) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    change s((a * b) • x, (a * b) • y) = s(a • b • x, a • b • y)
    rw [mul_smul, mul_smul]

theorem translateEdge_inv (a : P) (e : Sym2 T.V) :
    T.translateEdge a⁻¹ (T.translateEdge a e) = e := by
  rw [← T.translateEdge_mul, inv_mul_cancel, T.translateEdge_one]

def edgeTransporters (L : List (Sym2 T.V)) : Set P :=
  {a | ∃ e ∈ L, T.translateEdge a e ∈ L}

variable {T} {x y : T.V}

theorem FreeOnEdges.finite_transporters (h : T.FreeOnEdges) (p : T.graph.Walk x y) :
    (T.edgeTransporters p.edges).Finite := by
  have he (e) (he : e ∈ p.edges) : Function.Injective (fun a => T.translateEdge a e) := by
    induction e using Sym2.inductionOn with
    | _ v z => exact h.injective (p.edges_subset_edgeSet he)
  let S := {e | e ∈ p.edges}
  have hs : S.Finite := List.finite_toSet _
  have hf : (⋃ e ∈ S, (fun a => T.translateEdge a e) ⁻¹' S).Finite :=
    hs.biUnion fun e h' => hs.preimage (he _ h').injOn
  exact hf.subset (fun _ ⟨e, he, hm⟩ => Set.mem_biUnion (show e ∈ S from he) hm)

theorem FreeOnEdges.transporters_lt (h : T.FreeOnEdges) (p : T.graph.Walk x y)
    (χ : P →* Multiplicative ℤ) (hs : ∃ a ∈ T.edgeTransporters p.edges, χ a ≠ 1)
    (b : P) (f : A →* P) (hi : Function.Injective f) (hf : ∀ a, χ (f a) = 1)
    (L : List (Sym2 T.V)) (hl : L = p.edges.map (T.translateEdge b)) :
    ((T.compHom f).edgeTransporters L).ncard < (T.edgeTransporters p.edges).ncard := by
  subst L
  let d := conjugateHom b⁻¹ f
  have hd : Function.Injective d := (MulAut.conj b⁻¹).injective.comp hi
  rw [← Set.ncard_image_of_injective _ hd]
  apply Set.ncard_lt_ncard _ (h.finite_transporters p)
  constructor
  · rintro _ ⟨a, ⟨e, he, he'⟩, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
    obtain ⟨z, hz, heq⟩ := List.mem_map.mp he'
    change T.translateEdge b z = T.translateEdge (f a) (T.translateEdge b v) at heq
    refine ⟨v, hv, ?_⟩
    change T.translateEdge (b⁻¹ * f a * (b⁻¹)⁻¹) v ∈ p.edges
    rw [inv_inv, T.translateEdge_mul, T.translateEdge_mul, ← heq, T.translateEdge_inv]
    exact hz
  intro hle
  obtain ⟨a, ha, hn⟩ := hs
  obtain ⟨c, _, rfl⟩ := hle ha
  apply hn
  change χ (b⁻¹ * f c * (b⁻¹)⁻¹) = 1
  rw [map_mul, map_mul, hf, mul_one, map_inv χ (b⁻¹), mul_inv_cancel]

variable (T)

def pathSubgroup (w : P) (L : List (Sym2 T.V)) : Subgroup P :=
  Subgroup.closure (insert w (T.edgeTransporters L))

theorem mem_pathSubgroup (w : P) (L : List (Sym2 T.V)) : w ∈ T.pathSubgroup w L :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem pathSubgroup_fg (h : T.FreeOnEdges) (w : P) (p : T.graph.Walk x y) :
    (T.pathSubgroup w p.edges).FG :=
  (Subgroup.fg_iff _).mpr ⟨_, rfl, (h.finite_transporters p).insert w⟩

theorem pathSubgroup_generates (w : P) (L : List (Sym2 T.V)) :
    let J := T.pathSubgroup w L
    let r : J := ⟨w, T.mem_pathSubgroup w L⟩
    (T.compHom J.subtype).pathSubgroup r L = ⊤ := by
  intro J r
  let U := (T.compHom J.subtype).pathSubgroup r L
  have h : J ≤ U.map J.subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro a (ha | ha)
    · exact ⟨r, (T.compHom J.subtype).mem_pathSubgroup r L, ha.symm⟩
    let b : J := ⟨a, Subgroup.subset_closure (Set.mem_insert_of_mem _ ha)⟩
    have hb : b ∈ (T.compHom J.subtype).edgeTransporters L := ha
    exact ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem _ hb), rfl⟩
  apply eq_top_iff.mpr
  intro b _
  obtain ⟨c, hc, heq⟩ := h b.2
  exact (show c = b from Subtype.ext heq) ▸ hc

theorem transporters_split (w : P) (L : List (Sym2 T.V)) (hg : T.pathSubgroup w L = ⊤)
    (hn : ¬ DetectsCharacters {w}) :
    ∃ χ : P →* Multiplicative ℤ, Function.Surjective χ ∧ χ w = 1 ∧
      ∃ a ∈ T.edgeTransporters L, χ a ≠ 1 := by
  unfold DetectsCharacters at hn
  push Not at hn
  obtain ⟨α, ha, b, hb⟩ := hn
  obtain ⟨χ, hs, he⟩ := exists_surjective_same_kernel α b hb
  have hw := (he w).mp (ha w (Set.mem_singleton _))
  refine ⟨χ, hs, hw, ?_⟩
  by_contra! h
  have hle : T.pathSubgroup w L ≤ χ.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro a (ha | ha)
    · exact MonoidHom.mem_ker.mpr (ha.symm ▸ hw)
    exact MonoidHom.mem_ker.mpr (h a ha)
  rw [hg] at hle
  exact hb ((he b).mpr (hle (Subgroup.mem_top b)))

end B0192.TreeAction

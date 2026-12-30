module

public import B0192.GraphRing.TreeRelator
public import B0192.GraphRing.RelativeRelators

public section

namespace B0192

open MulAction SimpleGraph Monoid.Coprod

universe u

variable {A B P G : Type u} [Group A] [Group B] [Group P] [Group G]
  {l : A →* P} {r : B →* P} (h : IsAmalgam l r 1 1)

theorem IsAmalgam.freeOnEdges : h.tree.FreeOnEdges := by
  rintro x y ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ a hx hy
  · exact h.edgeEmbedding.free (a := g) rfl a hx hy
  exact h.edgeEmbedding.free (a := g) rfl a hy hx

theorem IsAmalgam.alternating_relator (hg : IsLocallyIndicable P)
    (L : List (A × B)) (hn : L ≠ []) (hl : ∀ x ∈ L, l x.1 ≠ 1 ∧ r x.2 ≠ 1)
    (hp : ∀ z : P, ∀ n : ℕ, 2 ≤ n → alternatingProduct l r L ≠ z ^ n) :
    h.tree.RelatorConclusion (alternatingProduct l r L) := by
  let e := h.edgeEmbedding
  let w := alternatingProduct l r L
  have hw : w * 1 = 1 * w := by simp
  have ho : e.l (1 * w) = w • e.l 1 := by rw [← hw, e.left]
  obtain ⟨p, he⟩ := h.exists_coset_walk 1 L
  let q : h.tree.graph.Walk (e.l 1) (w • e.l 1) := p.copy rfl ho
  have hq : q.edges = (alternatingPrefixes l r 1 L).map e.edge := by
    unfold q
    rw [Walk.edges_copy]
    exact he
  refine TreeAction.relatorConclusion hg h.freeOnEdges hp q ?_ ?_
  · have hh : (h.tree.smulWalk w q).edges =
        (alternatingPrefixes l r (1 * w) L).map e.edge := by
      rw [h.tree.edges_smulWalk, hq, ← hw, alternatingPrefixes_translate, List.map_map,
        List.map_map]
      exact List.map_congr_left fun a _ => e.edge_map a w
    have hc := alternatingPrefixes_chain l r e.edge e.injective 1 (L ++ L)
      (fun x hx => hl x ((List.mem_append.mp hx).elim id id))
    apply (h.tree.isTree.isAcyclic.isPath_iff_isChain _).mpr
    change List.IsChain (· ≠ ·) (q.append (h.tree.smulWalk w q)).edges
    rw [Walk.edges_append, hq, hh]
    rw [alternatingPrefixes_append, List.map_append] at hc
    exact hc.tail
  rw [hq]
  obtain ⟨x, M, rfl⟩ := List.exists_cons_of_ne_nil hn
  rw [alternatingPrefixes_cons, List.map_cons]
  exact ⟨_, _, List.mem_cons_self⟩

theorem IsAmalgam.relativeCombination_of_tree {q : P →* G} (hr : h.tree.RelativeImage q) :
    RelativeCombination (q.comp l) (q.comp r) := by
  intro H K _ _ p X hh ha hb
  apply hr H K p X hh
  intro x
  change CosetVertex l.range r.range at x
  change X.HasHughesFree (((stabilizer P x).map q).comap p)
  rcases x with x | x
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change X.HasHughesFree (((stabilizer P (leftVertex l.range r.range g)).map q).comap p)
    rw [stabilizer_leftVertex, ← conjugateHom_range]
    apply X.hasHughesFree_of_le _ (ha (q g))
    apply Subgroup.comap_mono
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨a, ?_⟩
    change q g * q (l a) * (q g)⁻¹ = q (g * l a * g⁻¹)
    rw [map_mul, map_mul, map_inv]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change X.HasHughesFree (((stabilizer P (rightVertex l.range r.range g)).map q).comap p)
  rw [stabilizer_rightVertex, ← conjugateHom_range]
  apply X.hasHughesFree_of_le _ (hb (q g))
  apply Subgroup.comap_mono
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  refine ⟨b, ?_⟩
  change q g * q (r b) * (q g)⁻¹ = q (g * r b * g⁻¹)
  rw [map_mul, map_mul, map_inv]

include h in
theorem IsAmalgam.relativeCombination_and_basis (hi : Function.Injective l)
    (hj : Function.Injective r) (ha : IsLocallyIndicable A) (hb : IsLocallyIndicable B)
    {w : P} (hl : ∀ a, ¬ IsConj w (l a)) (hr : ∀ b, ¬ IsConj w (r b))
    (hp : ∀ z : P, ∀ n : ℕ, 2 ≤ n → w ≠ z ^ n) :
    let q := QuotientGroup.mk' (Subgroup.normalClosure {w})
    RelativeCombination (q.comp l) (q.comp r) ∧ HasCohenLyndonBasis w := by
  have hL : IsLocallyIndicable l.range := isLocallyIndicable_of_injective
    (MonoidHom.ofInjective hi).symm.toMonoidHom (MonoidHom.ofInjective hi).symm.injective ha
  have hR : IsLocallyIndicable r.range := isLocallyIndicable_of_injective
    (MonoidHom.ofInjective hj).symm.toMonoidHom (MonoidHom.ofInjective hj).symm.injective hb
  have hg := cosetTree_locallyIndicable h.isTree hL hR (by rw [h.intersection]; infer_instance)
  obtain ⟨L, hc, hn, he, _⟩ := h.exists_cyclically_reduced hl hr
  have ht (x) (hx : x ∈ L) : l x.1 ≠ 1 ∧ r x.2 ≠ 1 :=
    ⟨fun h => (he x hx).1 (hi (h.trans (map_one l).symm)),
      fun h => (he x hx).2 (hj (h.trans (map_one r).symm))⟩
  obtain ⟨hv, hk⟩ := h.alternating_relator hg L (List.length_pos_iff.mp hn) ht
    (nonpower_of_isConj hc hp)
  refine ⟨h.relativeCombination_of_tree ?_, hasCohenLyndonBasis_of_isConj hc.symm hk⟩
  suffices ∀ (N : Subgroup P) [N.Normal], N = Subgroup.normalClosure {alternatingProduct l r L} →
      h.tree.RelativeImage (QuotientGroup.mk' N) from this _ (normalClosure_eq_of_isConj hc)
  intro N _ hN
  subst N
  exact hv

theorem oneRelatorProduct_relativeCombination_and_basis (ha : IsLocallyIndicable A)
    (hb : IsLocallyIndicable B) {w : Monoid.Coprod A B} (hm : IsMixed w)
    (hp : ¬ IsProperPower w) : HasRelativeCombination w ∧ HasCohenLyndonBasis w :=
  isAmalgam_coprod.relativeCombination_and_basis inl_injective inr_injective ha hb hm.1 hm.2
    (fun z n hn he => hp ⟨z, n, hn, he⟩)

theorem oneRelatorTheorems : OneRelatorProductEmbedding.{u} ∧
    OneRelatorProductHereditary.{u} ∧ OneRelatorEmbedding.{u} ∧ OneRelatorCoherence.{u} :=
  oneRelatorConsequences_of_combination_and_basis
    (fun _ _ _ _ _ _ _ ha hb hm hp => oneRelatorProduct_relativeCombination_and_basis ha hb hm hp)


end B0192

module

public import B0192.Tree.Transversal
public import B0192.GraphRing.ConjugateSubgroups

public section

namespace B0192.TreeAction

open SimpleGraph MulAction

universe u

variable {G : Type u} [Group G] (T : TreeAction G)

theorem exists_character_of_neighbor_orbits
    (hfin : ∃ F : Finset T.V, ∀ v, ∃ g : G, ∃ f ∈ F, v = g • f)
    (h : ∀ x : T.V, ∃ y z, T.graph.Adj x y ∧ T.graph.Adj x z ∧
      ∀ a : G, a • x = x → a • y ≠ z) :
    ∃ χ : G →* Multiplicative ℤ, Function.Surjective χ := by
  classical
  obtain ⟨R, hr, hc⟩ := T.exists_representativeTree hfin
  apply T.exists_surjective_of_not_edgesCovered hr hc
  intro he
  let V := (R : Set T.V)
  let Γ := T.graph.induce V
  have ht : Γ.IsTree := ⟨hr.2, T.isTree.isAcyclic.induce V⟩
  have hn (v : V) : ∃ y z : V, Γ.Adj v y ∧ Γ.Adj v z ∧ y ≠ z := by
    obtain ⟨y, z, hy, hz, hh⟩ := h v
    obtain ⟨a, ha, b, hb, hvb, rfl⟩ := he _ v.2 y hy
    obtain ⟨c, h'c, d, hd, hvd, rfl⟩ := he _ v.2 z hz
    refine ⟨⟨b, hb⟩, ⟨d, hd⟩, hvb, hvd, fun hbd => ?_⟩
    exact hh (c * a⁻¹) ((stabilizer G v.val).mul_mem h'c
      ((stabilizer G v.val).inv_mem ha))
      (by rw [mul_smul, inv_smul_smul, show b = d from congrArg Subtype.val hbd])
  obtain ⟨o⟩ := ht.connected.nonempty
  obtain ⟨a, b, _, _, hab⟩ := hn o
  let _ : Nontrivial V := ⟨a, b, hab⟩
  let _ : Fintype V := R.finite_toSet.fintype
  obtain ⟨v, hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨y, z, hy, hz, hyz⟩ := hn v
  exact hyz ((degree_eq_one_iff_existsUnique_adj.mp hv).unique hy hz)

theorem finite_vertex_orbits_subgroup (N : Subgroup G) [N.Normal] [N.FiniteIndex]
    (F : Finset T.V) (hF : ∀ v, ∃ g : G, ∃ f ∈ F, v = g • f) :
    ∃ S : Finset T.V, ∀ v, ∃ g : N, ∃ f ∈ S, v = g.val • f := by
  classical
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  let q := QuotientGroup.mk' N
  let S := (Finset.univ : Finset (G ⧸ N)).biUnion fun d => F.image fun x => d.out • x
  refine ⟨S, fun v => ?_⟩
  obtain ⟨a, f, hf, rfl⟩ := hF v
  have ha : a * (q a).out⁻¹ ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (a * (q a).out⁻¹) = 1
    rw [map_mul, map_inv]
    exact mul_inv_eq_one.mpr (QuotientGroup.out_eq' (q a)).symm
  exact ⟨⟨_, ha⟩, (q a).out • f, Finset.mem_biUnion.mpr
    ⟨q a, Finset.mem_univ _, Finset.mem_image.mpr ⟨f, hf, rfl⟩⟩,
    by change a • f = (a * (q a).out⁻¹) • (q a).out • f
       rw [mul_smul, inv_smul_smul]⟩

end B0192.TreeAction

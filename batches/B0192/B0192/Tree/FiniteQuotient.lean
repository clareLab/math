module

public import B0192.Tree.Projection
public import Mathlib.GroupTheory.Finiteness

@[expose] public section

namespace B0192.TreeAction

universe u

open MulAction SimpleGraph

variable {G : Type u} [Group G] (T : TreeAction G)

def HasFiniteQuotient : Prop :=
  ∃ F : Finset T.V, (∀ v, ∃ g : G, g • v ∈ F) ∧
    ∀ x y, T.graph.Adj x y → ∃ g : G, g • x ∈ F ∧ g • y ∈ F

theorem hasFiniteQuotient_of_finite_orbits [IsMulFG G]
    (h : ∃ F : Finset T.V, ∀ v, ∃ g : G, ∃ f ∈ F, v = g • f) :
    T.HasFiniteQuotient := by
  classical
  obtain ⟨R, hr⟩ := h
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  obtain ⟨S, hs⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  let A := R ∪ S.image (fun g => g • o)
  let F := A.biUnion fun a => (T.path o a).support.toFinset
  have hf (a) (ha : a ∈ A) (v) (hv : v ∈ (T.path o a).support) : v ∈ F :=
    Finset.mem_biUnion.mpr ⟨a, ha, List.mem_toFinset.mpr hv⟩
  refine ⟨F, fun v => ?_, fun x y hxy => ?_⟩
  · obtain ⟨g, f, hfr, rfl⟩ := hr v
    refine ⟨g⁻¹, ?_⟩
    rw [inv_smul_smul]
    exact hf f (Finset.mem_union_left _ hfr) _ (T.path o f).end_mem_support
  by_contra hn
  let c (a b : T.V) : ℤ := if a = x ∧ b = y then 1 else 0
  let E (a b : T.V) := c a b - c b a
  obtain ⟨P, hp⟩ := exists_potential_of_isTree T.isTree E
    (fun a b _ => by simp [E])
  have he (g : G) (a b : T.V) (ha : a ∈ F) (hb : b ∈ F) : c (g • a) (g • b) = 0 := by
    refine ite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact hn ⟨g⁻¹, by rwa [inv_smul_smul], by rwa [inv_smul_smul]⟩
  have hc (g : G) (a) (ha : a ∈ A) : P (g • a) = P (g • o) := by
    rw [← sub_eq_zero, potential_sub_eq_walkSum hp (T.smulWalk g (T.path o a))]
    refine (walkSum_map E (T.smulHom g) (T.path o a)).trans ?_
    refine walkSum_eq_zero _ (F : Set T.V) ?_ _ (hf a ha)
    intro v w hv hw _
    change c (g • v) (g • w) - c (g • w) (g • v) = 0
    rw [he _ _ _ hv hw, he _ _ _ hw hv, sub_self]
  have hg (b : G) (g : G) : P (g • b • o) = P (g • o) := by
    have hb : b ∈ Subgroup.closure (S : Set G) := by rw [hs]; exact Subgroup.mem_top _
    induction hb using Subgroup.closure_induction generalizing g with
    | mem b hb => exact hc _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
    | one => rw [one_smul]
    | mul a b _ _ ha hb => rw [mul_smul, ← mul_smul g, hb, mul_smul, ha]
    | inv a _ ha =>
      have hh := ha (g * a⁻¹)
      rw [mul_smul, inv_smul_smul, mul_smul] at hh
      exact hh.symm
  have hall (v : T.V) : P v = P o := by
    obtain ⟨g, f, hfr, rfl⟩ := hr v
    rw [hc g f (Finset.mem_union_left _ hfr)]
    simpa only [one_smul] using hg g 1
  have hh := hp x y hxy
  simp [hall x, hall y, E, c, hxy.symm.ne] at hh

theorem exists_subtree_hasFiniteQuotient [IsMulFG G] :
    ∃ (W : Set T.V) (hW : ∀ (g : G) x, x ∈ W → g • x ∈ W)
      (hc : (T.graph.induce W).Connected), (T.subtree W hW hc).HasFiniteQuotient := by
  classical
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  obtain ⟨S, hs⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  let W := T.orbitHull o
  have hW : ∀ (g : G) x, x ∈ W → g • x ∈ W := fun g x hx => T.smul_mem_orbitHull o g hx
  have hc := T.orbitHull_connected o
  refine ⟨W, hW, hc, (T.subtree W hW hc).hasFiniteQuotient_of_finite_orbits ?_⟩
  obtain ⟨F, hf, he⟩ := T.exists_finset_orbitHull o S hs
  refine ⟨(F.subtype (· ∈ W) : Finset W), fun v => ?_⟩
  obtain ⟨g, f, hfr, h⟩ := he (T.ofSubtree v) (T.ofSubtree v).2
  exact ⟨g, T.toSubtree hW hc ⟨f, hf f hfr⟩, Finset.mem_subtype.mpr hfr, T.subtree_ext h⟩

end B0192.TreeAction

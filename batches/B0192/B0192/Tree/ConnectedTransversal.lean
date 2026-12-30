module

public import B0192.Tree.Transversal
public import Mathlib.Order.Zorn

@[expose] public section

namespace B0192.TreeAction

open SimpleGraph

universe u

variable {H : Type u} [Group H] (T : TreeAction H)

def IsPartialTransversal (R : Set T.V) : Prop :=
  (∀ a ∈ R, ∀ b ∈ R, ∀ g : H, g • a = b → a = b) ∧ (T.graph.induce R).Connected

theorem isPartialTransversal_sUnion {c : Set (Set T.V)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty)
    (ht : ∀ R ∈ c, T.IsPartialTransversal R) : T.IsPartialTransversal (⋃₀ c) := by
  have he (x y : T.V) (hx : x ∈ ⋃₀ c) (hy : y ∈ ⋃₀ c) :
      ∃ R ∈ c, x ∈ R ∧ y ∈ R := by
    obtain ⟨A, ha, hx⟩ := Set.mem_sUnion.mp hx
    obtain ⟨B, hb, hy⟩ := Set.mem_sUnion.mp hy
    by_cases h : A = B
    · subst B
      exact ⟨A, ha, hx, hy⟩
    rcases hc ha hb h with h | h
    · exact ⟨B, hb, h hx, hy⟩
    · exact ⟨A, ha, hx, h hy⟩
  refine ⟨?_, { preconnected := ?_, nonempty := ?_ }⟩
  · intro x hx y hy g hg
    obtain ⟨R, hr, h₁, h₂⟩ := he x y hx hy
    exact (ht R hr).1 x h₁ y h₂ g hg
  · intro x y
    obtain ⟨R, hr, h₁, h₂⟩ := he x y x.2 y.2
    let i : T.graph.induce R →g T.graph.induce (⋃₀ c) :=
      ⟨fun z => ⟨z.val, Set.mem_sUnion.mpr ⟨R, hr, z.2⟩⟩, fun h => h⟩
    exact ((ht R hr).2.preconnected ⟨x, h₁⟩ ⟨y, h₂⟩).map i
  obtain ⟨R, hr⟩ := hne
  obtain ⟨x⟩ := (ht R hr).2.nonempty
  exact ⟨⟨x.val, Set.mem_sUnion.mpr ⟨R, hr, x.2⟩⟩⟩

theorem exists_connected_transversal :
    ∃ R : Set T.V, T.IsPartialTransversal R ∧ ∀ v, ∃ g : H, ∃ r ∈ R, v = g • r := by
  obtain ⟨o⟩ := T.isTree.connected.nonempty
  have ho : T.IsPartialTransversal {o} := by
    refine ⟨fun a ha b hb _ _ => ?_, induce_singleton_connected _ _⟩
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  obtain ⟨R, hsub, hR, hmax⟩ := zorn_subset_nonempty
    {S | T.IsPartialTransversal S} (fun c h hc hn =>
      ⟨⋃₀ c, T.isPartialTransversal_sUnion hc hn (fun _ hs => h hs),
        fun _ hs => Set.subset_sUnion_of_mem hs⟩) {o} ho
  change T.IsPartialTransversal R at hR
  refine ⟨R, hR, fun v => ?_⟩
  let M : Set T.V := {w | ∃ g : H, ∃ r ∈ R, w = g • r}
  have hm : R ⊆ M := fun x hx => ⟨1, x, hx, (one_smul H x).symm⟩
  by_contra hv
  obtain ⟨q⟩ := T.isTree.connected.preconnected o v
  obtain ⟨_, b, hab, ⟨g, a, ha, rfl⟩, hb⟩ :=
    exists_adj_mem_not_mem M q (hm (hsub (Set.mem_singleton o))) hv
  let w := g⁻¹ • b
  have hw : w ∉ M := by
    rintro ⟨k, r, hr, he⟩
    exact hb ⟨g * k, r, hr, by rw [mul_smul, ← he, smul_inv_smul]⟩
  have hadj : T.graph.Adj a w := by
    have hh := T.map_adj g⁻¹ hab
    rwa [inv_smul_smul] at hh
  have hi : T.IsPartialTransversal (R ∪ {w}) := by
    refine ⟨?_, connected_induce_union hR.2.preconnected
      (induce_singleton_connected _ _).preconnected ha (Set.mem_singleton w) hadj⟩
    intro x hx y hy k hk
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hR.1 x hx y hy k hk
    · exact (hw ⟨k, x, hx, (Set.mem_singleton_iff.mp hy).symm.trans hk.symm⟩).elim
    · exact (hw ⟨k⁻¹, y, hy, by rw [← hk, inv_smul_smul]; exact
        (Set.mem_singleton_iff.mp hx).symm⟩).elim
    exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  exact hw (hm (hmax hi Set.subset_union_left (Or.inr (Set.mem_singleton w))))

end B0192.TreeAction

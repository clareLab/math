module

public import B0192.Tree.CosetImmersion
public import B0192.Tree.FundamentalDomain
public import Mathlib.GroupTheory.FreeGroup.Basic

public section

namespace B0192.TreeAction

open MulAction

universe u v

variable {H : Type u} [Group H] (T : TreeAction H)

theorem exists_stabilizer_presentation
    (hg : Subgroup.closure {g : H | ∃ v : T.V, g • v = v} = ⊤)
    (ht : ∀ x y, T.graph.Adj x y → ∀ g : H, g • x = x → g • y = y → g = 1) :
    ∃ R : Set T.V, T.IsPartialTransversal R ∧
      (∀ v, ∃ g : H, ∃ r ∈ R, v = g • r) ∧
      ∀ (F : Type v) [Group F] (f : F →* H) (B : R → Subgroup F),
        (∀ r : R, (B r).map f = stabilizer H r.val) →
        (∀ r : R, ∀ g ∈ B r, f g = 1 → g = 1) →
        Subgroup.closure {g : F | ∃ r : R, g ∈ B r} = ⊤ → Function.Bijective f := by
  obtain ⟨R, hr, hc, hgen⟩ := T.exists_generating_transversal hg
  refine ⟨R, hr, hc, fun F _ f B he hi hb => ⟨?_, ?_⟩⟩
  · apply T.injective_of_stabilizers B f hr ht hi hb
    intro r g h
    apply mem_stabilizer_iff.mp
    rw [← he]
    exact ⟨g, h, rfl⟩
  have htop : f.range = ⊤ := by
    apply hgen
    intro r
    rw [← he]
    rintro _ ⟨g, _, rfl⟩
    exact ⟨g, rfl⟩
  intro y
  change y ∈ f.range
  rw [htop]
  exact Subgroup.mem_top _

theorem exists_free_presentation
    (hg : Subgroup.closure {g : H | ∃ v : T.V, g • v = v} = ⊤)
    (ht : ∀ x y, T.graph.Adj x y → ∀ g : H, g • x = x → g • y = y → g = 1) :
    ∃ R : Set T.V, T.IsPartialTransversal R ∧
      (∀ v, ∃ g : H, ∃ r ∈ R, v = g • r) ∧
      ∀ (I : Type v) (f : FreeGroup I →* H) (B : R → Subgroup (FreeGroup I)),
        (∀ r : R, (B r).map f = stabilizer H r.val) →
        (∀ r : R, ∀ g ∈ B r, f g = 1 → g = 1) →
        (∀ i, ∃ r : R, FreeGroup.of i ∈ B r) → Function.Bijective f := by
  obtain ⟨R, hr, hc, hp⟩ := T.exists_stabilizer_presentation hg ht
  refine ⟨R, hr, hc, fun I f B he hi hb => hp _ f B he hi ?_⟩
  refine eq_top_iff.mpr fun x hx => ?_
  clear hx
  induction x with
  | one => exact Subgroup.one_mem _
  | of i => exact Subgroup.subset_closure (hb i)
  | inv_of _ h => exact Subgroup.inv_mem _ h
  | mul _ _ h h' => exact Subgroup.mul_mem _ h h'

end B0192.TreeAction

module

public import B0192.Tree.GroupPushout
public import Mathlib.GroupTheory.Finiteness

public section

namespace B0192.IsGroupPushout

universe u

variable {G A B C : Type u} [Group G] [Group A] [Group B] [Group C]
    {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G}
    (h : IsGroupPushout i j l r)

include h

theorem finite_left_support (g : G) : ∃ S : Finset A,
    ∀ f : G → ℤ, (∀ a ∈ S, ∀ x, f (x * l a) = f x) →
      (∀ b : B, ∀ x, f (x * r b) = f x) → ∀ x, f (x * g) = f x := by
  classical
  revert g
  apply h.induction
  · intro a
    exact ⟨{a}, fun _ hs _ => hs a (Finset.mem_singleton_self _)⟩
  · intro b
    exact ⟨∅, fun _ _ ht => ht b⟩
  · intro y z hy hz
    obtain ⟨S, hS⟩ := hy
    obtain ⟨T, hT⟩ := hz
    refine ⟨S ∪ T, fun f hf hr x => ?_⟩
    rw [← mul_assoc, hT f (fun a ha => hf a (Finset.mem_union_right _ ha)) hr,
      hS f (fun a ha => hf a (Finset.mem_union_left _ ha)) hr]

theorem fg_left [IsMulFG G] [IsMulFG C] (hl : Function.Injective l) : IsMulFG A := by
  classical
  obtain ⟨F, hF⟩ := Group.isMulFG_iff.mp (inferInstance : IsMulFG G)
  choose s hs using h.finite_left_support
  let S := F.biUnion s
  let L := i.range ⊔ Subgroup.closure (S : Set A)
  have hc : i.range.FG := IsMulFG.of_surjective i.rangeRestrict i.rangeRestrict_surjective
  have hf : L.FG := hc.sup ((Subgroup.fg_iff _).mpr ⟨_, rfl, S.finite_toSet⟩)
  let N := L.map l
  let c (g : G) : ℤ := if g ∈ N then 1 else 0
  have he (g : G) (a : A) (ha : a ∈ L) : c (g * l a) = c g := by
    have hh : l a ∈ N := ⟨a, ha, rfl⟩
    have hi : g * l a ∈ N ↔ g ∈ N :=
      ⟨fun h => by simpa using N.mul_mem h (N.inv_mem hh), fun h => N.mul_mem h hh⟩
    simp [c, hi]
  obtain ⟨p, hp, hq⟩ := h.potential c (fun g z => he g (i z)
    ((show i.range ≤ L from le_sup_left) ⟨z, rfl⟩))
  let f (x) := p x + c x
  let D : Subgroup G :=
    { carrier := {g | ∀ x, f (x * g) = f x}
      one_mem' := fun x => by rw [mul_one]
      mul_mem' := by
        intro a b ha hb x
        rw [← mul_assoc]
        exact (hb _).trans (ha _)
      inv_mem' := by
        intro g hg x
        exact (hg (x * g⁻¹)).symm.trans (congrArg f (inv_mul_cancel_right x g)) }
  have hd : Subgroup.closure (F : Set G) ≤ D := by
    rw [Subgroup.closure_le]
    intro g hg
    apply hs g f _ (fun b x => hq x _ ⟨b, rfl⟩)
    intro a ha x
    have ha' : a ∈ L := (show Subgroup.closure (S : Set A) ≤ L from le_sup_right)
      (Subgroup.subset_closure (Finset.mem_biUnion.mpr ⟨g, hg, ha⟩))
    exact congrArg₂ (· + ·) (hp x _ ⟨a, rfl⟩) (he x a ha')
  rw [hF] at hd
  have ht : L = ⊤ := by
    apply top_unique
    intro a _
    have hh : f (1 * l a) = f 1 := (show ∀ x, f (x * l a) = f x from hd (Subgroup.mem_top _)) 1
    unfold f at hh
    rw [hp 1 _ ⟨a, rfl⟩, one_mul, add_right_inj] at hh
    have hm : l a ∈ N := by
      by_contra hn
      simp [c, hn] at hh
    obtain ⟨b, hb, he'⟩ := hm
    exact hl he' ▸ hb
  rw [ht] at hf
  exact Subgroup.isMulFG_top_iff.mp hf

end B0192.IsGroupPushout

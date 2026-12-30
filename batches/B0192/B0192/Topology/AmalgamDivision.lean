module

public import B0192.Topology.AbelianSide
public import B0192.Topology.AmalgamGeneration
public import B0192.Topology.AmalgamIndex

public section

namespace B0192.IsGroupPushout

open MulAction

universe u

variable {G A B C K : Type u} [Group G] [Group A] [Group B] [Group C] [DivisionRing K]
    {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G}
    (h : IsGroupPushout i j l r)

include h

theorem surjective_left_of_le (he : r.range ≤ l.range) : Function.Surjective l :=
  h.induction (fun x => x ∈ l.range) (fun a => ⟨a, rfl⟩) (fun b => he ⟨b, rfl⟩)
    (fun _ _ => l.range.mul_mem)

theorem left_character [IsMulFG G] [IsMulFG C] (hl : Function.Injective l)
    (hd : ∀ L : Subgroup G, L ≠ ⊥ → L.FG → L.index = 0 →
      ∃ χ : L →* Multiplicative ℤ, Function.Surjective χ)
    (ha : ¬ l.range ≤ r.range) (hb : ¬ r.range ≤ l.range) :
    ∃ χ : A →* Multiplicative ℤ, Function.Surjective χ := by
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.mp ha
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.mp hb
  have hn : l.range ≠ ⊥ := fun he => ha' (he.le.trans bot_le ha)
  let _ := h.fg_left hl
  have hf : l.range.FG := IsMulFG.of_surjective l.rangeRestrict l.rangeRestrict_surjective
  obtain ⟨χ, hχ⟩ := hd _ hn hf (infinite_left_cosets_of_tree h.isTree a b ha hb ha' hb')
  exact ⟨χ.comp l.rangeRestrict, hχ.comp l.rangeRestrict_surjective⟩

theorem hasLinnellDivisionRings [Group.ResiduallyFinite G] [IsMulFG G] [IsMulFG C]
    (ht : IsTorsionFreeGroup G) (hi : Function.Injective i) (hj : Function.Injective j)
    (hc : ∀ a b : C, a * b = b * a)
    (hd : ∀ L : Subgroup G, L ≠ ⊥ → L.FG → L.index = 0 →
      ∃ χ : L →* Multiplicative ℤ, Function.Surjective χ)
    (hn : ∀ (N : Subgroup G) (χ : N →* Multiplicative ℤ),
      Function.Surjective χ → IsLocallyIndicable N)
    (hA : HasLinnellDivisionRings K A) (hB : HasLinnellDivisionRings K B) :
    HasLinnellDivisionRings K G := by
  obtain ⟨hl, hr⟩ := h.injective hi hj
  by_cases ha : l.range ≤ r.range
  · exact hB.of_equiv (MulEquiv.ofBijective r ⟨hr, h.symm.surjective_left_of_le ha⟩)
  by_cases hb : r.range ≤ l.range
  · exact hA.of_equiv (MulEquiv.ofBijective l ⟨hl, h.surjective_left_of_le hb⟩)
  obtain ⟨N, hN, hf, χ, hs⟩ := h.virtual_character_of_abelian_edge hi hj hc
    (h.left_character hl hd ha hb) (h.symm.left_character hr hd hb ha)
  let T := cosetTreeAction l.range r.range h.isTree
  let P (D : Type u) [Group D] := HasLinnellDivisionRings K D
  have hv : ∀ v : T.V, HasLinnellDivisionRings K (stabilizer G v) :=
    cosetTree_stabilizer h.isTree (P := @P)
      (fun e h => HasLinnellDivisionRings.of_equiv e h) (hA.of_equiv (MonoidHom.ofInjective hl))
      (hB.of_equiv (MonoidHom.ofInjective hr))
  intro X
  have hex (v : T.V) : ∃ t : DivRep (X.sub (stabilizer G v)), X.IsLinnell _ t := by
    obtain ⟨t, h', _⟩ := hv v (X.restrict _)
    exact ⟨_, X.isLinnell_of_restrict _ h'⟩
  choose t he using hex
  exact (graphDescent G K T N X t ht (hn N χ hs) he).1

end B0192.IsGroupPushout

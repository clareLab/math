module

public import B0192.Tree.AmalgamCharacter
public import B0192.Topology.OpenCover
public import B0192.Topology.Theorems
public import B0192.Descent.FreeProduct

public section

namespace B0192

open MulAction FundamentalInclusion

universe u

variable {G A B C K : Type u} [Group G] [Group A] [Group B] [Group C] [DivisionRing K]

theorem exists_noncommuting_of_torsion_abelianization (ht : IsTorsionFreeGroup G)
    (l : A →* G) (a : A) (ha : l a ≠ 1)
    (hf : IsOfFinOrder (Group.Abelianization.of a)) :
    ∃ x y : A, l x * l y ≠ l y * l x := by
  by_contra! h
  have hc : ∀ x y : l.range, x * y = y * x := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext (h x y)
  let _ : CommGroup l.range := { (inferInstance : Group l.range) with mul_comm := hc }
  let f := l.range.subtype.comp (Group.Abelianization.lift l.rangeRestrict)
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  apply ha
  apply ht
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  change f (Group.Abelianization.of a) ^ n = 1
  rw [← map_pow, he, map_one]

theorem IsGroupPushout.virtualIndicability_and_linnell [Group.ResiduallyFinite G]
    {i : C →* A} {j : C →* B} {l : A →* G} {r : B →* G} (h : IsGroupPushout i j l r)
    (ht : IsTorsionFreeGroup G)
    (hd : ∀ (N : Subgroup G) (χ : N →* Multiplicative ℤ),
      Function.Surjective χ → IsLocallyIndicable N)
    (hc : ∀ a b : C, a * b = b * a)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (ha : ∃ c : C, c ≠ 1 ∧ IsOfFinOrder (Group.Abelianization.of (i c)))
    (hb : ∃ c : C, c ≠ 1 ∧ IsOfFinOrder (Group.Abelianization.of (j c)))
    (hA : HasLinnellDivisionRings K A) (hB : HasLinnellDivisionRings K B) :
    IsVirtuallyLocallyIndicable G ∧ HasLinnellDivisionRings K G := by
  obtain ⟨hl, hr⟩ := h.injective hi hj
  obtain ⟨a, ha, h₁⟩ := ha
  obtain ⟨b, hb, h₂⟩ := hb
  have hna : l (i a) ≠ 1 := fun e => ha ((hl.comp hi)
    (e.trans (map_one (l.comp i)).symm))
  have hnb : r (j b) ≠ 1 := fun e => hb ((hr.comp hj)
    (e.trans (map_one (r.comp j)).symm))
  obtain ⟨N, hn, hf, χ, hs⟩ := h.exists_finiteIndex_character hc
    (exists_noncommuting_of_torsion_abelianization ht l _ hna h₁)
    (exists_noncommuting_of_torsion_abelianization ht r _ hnb h₂)
  have hu := hd N χ hs
  let T := cosetTreeAction l.range r.range h.isTree
  let P (D : Type u) [Group D] := HasLinnellDivisionRings K D
  have hv : ∀ v : T.V, HasLinnellDivisionRings K (stabilizer G v) :=
    cosetTree_stabilizer h.isTree (P := @P)
      (fun e h => HasLinnellDivisionRings.of_equiv e h) (hA.of_equiv (MonoidHom.ofInjective hl))
      (hB.of_equiv (MonoidHom.ofInjective hr))
  refine ⟨⟨N, hn, hf, hu⟩, fun X => ?_⟩
  have hex (v : T.V) : ∃ j : DivRep (X.sub (stabilizer G v)), X.IsLinnell _ j := by
    obtain ⟨j, hj, _⟩ := hv v (X.restrict _)
    exact ⟨_, X.isLinnell_of_restrict _ hj⟩
  choose t he using hex
  exact (graphDescent G K T N X t ht hu he).1

theorem NoncompactCoverCharacters.of_separating_surface
    {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] {o : X} [Group.ResiduallyFinite (FundamentalGroup X o)]
    (hm : IsThreeManifold X) (hd : NoncompactCoverCharacters X)
    (ht : IsTorsionFreeGroup (FundamentalGroup X o))
    {U V : Set X} (hu : o ∈ U) (hv : o ∈ V) (uo : IsOpen U) (vo : IsOpen V)
    (hc : U ∪ V = Set.univ) (pu : IsPathConnected U) (pv : IsPathConnected V)
    (pc : IsPathConnected (U ∩ V))
    (hU : HasLinnellDivisionRings K (FundamentalGroup U ⟨o, hu⟩))
    (hV : HasLinnellDivisionRings K (FundamentalGroup V ⟨o, hv⟩)) :
    let a : o ∈ U ∩ V := ⟨hu, hv⟩
    let i := inclusion a Set.inter_subset_left
    let j := inclusion a Set.inter_subset_right
    (∀ x y : FundamentalGroup ↥(U ∩ V) ⟨o, a⟩, x * y = y * x) →
      Function.Injective (ambient a) →
      (∃ x, x ≠ 1 ∧ IsOfFinOrder (Group.Abelianization.of (i x))) →
      (∃ x, x ≠ 1 ∧ IsOfFinOrder (Group.Abelianization.of (j x))) →
      IsVirtuallyLocallyIndicable (FundamentalGroup X o) ∧
        HasLinnellDivisionRings K (FundamentalGroup X o) := by
  intro a i j hcomm hi hl hr
  have hinj (S : Set X) (h : U ∩ V ⊆ S) : Function.Injective (inclusion a h) := by
    intro x y he
    apply hi
    rw [← ambient_inclusion a h x, ← ambient_inclusion a h y, he]
  exact (vanKampen hm hu hv uo vo hc pu pv pc).virtualIndicability_and_linnell ht
    (hd.locallyIndicable hm o) hcomm (hinj U Set.inter_subset_left)
    (hinj V Set.inter_subset_right) hl hr hU hV


end B0192

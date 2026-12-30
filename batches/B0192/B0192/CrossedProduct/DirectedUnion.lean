module

public import B0192.GraphRing.Ultraproduct
public import B0192.GraphRing.FinitelyGenerated

@[expose] public section

namespace B0192

universe u

open Filter

variable {G K : Type u} [Group G] [DivisionRing K]

theorem isLocallyIndicable_of_cofinal
    (h : ∀ M : Subgroup G, M.FG → ∃ L : Subgroup G, M ≤ L ∧ IsLocallyIndicable L) :
    IsLocallyIndicable G := by
  intro M hm hfg
  obtain ⟨L, hl, hL⟩ := h M hfg
  have hi := isLocallyIndicable_of_le hl hL
  let e : M ≃* (⊤ : Subgroup M) := Subgroup.topEquiv.symm
  have hn : (⊤ : Subgroup M) ≠ ⊥ := by
    intro he
    apply hm
    refine (Subgroup.eq_bot_iff_forall M).mpr fun x hx => ?_
    have ht : (⟨x, hx⟩ : M) ∈ (⊤ : Subgroup M) := Subgroup.mem_top _
    rw [he, Subgroup.mem_bot] at ht
    exact congrArg Subtype.val ht
  have ht : (⊤ : Subgroup M).FG := by
    let _ : IsMulFG M := hfg
    exact IsMulFG.of_surjective e.toMonoidHom e.surjective
  obtain ⟨φ, hp⟩ := hi ⊤ hn ht
  exact ⟨φ.comp e.toMonoidHom, hp.comp e.surjective⟩

namespace CrossedProduct

variable (X : CrossedProduct K G)

theorem hasUniqueLinnell_of_cofinal {N : Subgroup G} [N.FiniteIndex] (hN : IsLocallyIndicable N)
    (h : ∀ M : Subgroup G, M.FG → ∃ L : Subgroup G, M ≤ L ∧
      ∃ V : DivRep (X.sub L), X.IsLinnell L V) : X.HasUniqueLinnell := by
  classical
  let l := Ultrafilter.of (atTop : Filter (Finset G))
  choose H hH V hv using fun s : Finset G =>
    h (Subgroup.closure (s : Set G)) ((Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩)
  have hh (g : G) : ∀ᶠ s in l, g ∈ H s :=
    ((eventually_mem_closure_finset g).filter_mono (Ultrafilter.of_le _)).mono
      fun s hs => hH s hs
  let S := fun s => ↥(X.sub (H s))
  let b := fun s => RingHom.id (S s)
  let f := reducedHom (l : Filter (Finset G)) S (fun s => X.sub (H s)) b
    (X.eventually_mem_sub H hh)
  obtain ⟨U, hu, _, hr⟩ := exists_epic_of_ultraproduct l V f
  have he : (U.comp ((RingHom.id X.R).comp (X.sub ⊤).subtype)).IsEpic := by
    change Subfield.closure (Set.range (U.map.comp (X.sub ⊤).subtype)) = ⊤
    have hs : Function.Surjective (X.sub ⊤).subtype := fun x => ⟨⟨x, X.mem_sub_top x⟩, rfl⟩
    rw [RingHom.coe_comp, hs.range_comp]
    exact hu
  exact X.hasUniqueLinnell_of_finiteIndex hN
    (X.isLinnell_of_ultraproduct l H hh hN (RingHom.id X.R) b f (fun _ => rfl) V hv U he hr)

theorem hasHughesFree_of_fg (hG : IsLocallyIndicable G)
    (h : ∀ M : Subgroup G, M.FG → X.HasHughesFree M) : X.HasHughesFree ⊤ := by
  have ht := isLocallyIndicable_of_injective _ (⊤ : Subgroup G).subtype_injective hG
  obtain ⟨U, hu, _⟩ := X.hasUniqueLinnell_of_cofinal ht (by
    intro M hm
    obtain ⟨V, hv⟩ := h M hm
    exact ⟨M, le_rfl, V, X.isLinnell_of_isHughesFree hv⟩)
  exact ⟨U, X.isHughesFree_of_isLinnell ht hu⟩

end CrossedProduct

theorem isHughesFreeEmbeddable_of_cofinal
    (h : ∀ M : Subgroup G, M.FG → ∃ L : Subgroup G, M ≤ L ∧ IsHughesFreeEmbeddable L) :
    IsHughesFreeEmbeddable G := by
  have hg := isLocallyIndicable_of_cofinal (G := G) fun M hm => by
    obtain ⟨L, hl, hh⟩ := h M hm
    exact ⟨L, hl, hh.1⟩
  refine ⟨hg, fun K _ X => X.hasHughesFree_of_fg hg fun M hm => ?_⟩
  obtain ⟨L, hl, hh⟩ := h M hm
  obtain ⟨V, hv⟩ := X.hasHughesFree_of_restrict L (hh.2 K (X.restrict L))
  obtain ⟨D, hd, _⟩ := hughesFree_restriction G K X L M V hl hv
  exact ⟨D, hd⟩

end B0192

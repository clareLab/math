module

public import B0192.CrossedProduct.DirectedUnion
public import B0192.GraphRing.Domination

@[expose] public section

namespace B0192

universe u

open Filter MulAction Matrix

variable {G K : Type u} [Group G] [DivisionRing K]

theorem IsLewin.isHughesFreeEmbeddable (h : IsLewin G) : IsHughesFreeEmbeddable G := by
  refine ⟨h.1, fun K _ X => ?_⟩
  obtain ⟨U, hu, _⟩ := h.2 K X
  exact ⟨U, hu⟩

theorem CrossedProduct.isUniversal_of_cofinal (X : CrossedProduct K G)
    {U : DivRep (X.sub ⊤)} (hu : X.IsHughesFree ⊤ U)
    (h : ∀ M : Subgroup G, M.FG → ∃ L : Subgroup G, M ≤ L ∧ IsLewin L) :
    U.IsUniversal := by
  classical
  refine ⟨hu.2.1, hu.2.2.1, fun D m n A => ?_⟩
  let H := fun s : Finset G => Subgroup.closure (s : Set G)
  have he : ∀ᶠ s in atTop, ∀ a b, (A a b).val ∈ X.sub (H s) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact X.eventually_mem_sub H eventually_mem_closure_finset _
  obtain ⟨s, hs⟩ := he.exists
  obtain ⟨L, hl, hL⟩ := h (H s) ((Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩)
  obtain ⟨V, hv, hV⟩ := hL.2 K (X.restrict L)
  let e := RingEquiv.ofBijective (X.restrictTop L) (X.restrictTop_bijective L)
  let B : Matrix (Fin m) (Fin n) (X.sub L) :=
    Matrix.of fun a b => ⟨(A a b).val, X.sub_mono hl (hs a b)⟩
  let ι := Subring.inclusion (X.sub_mono (show L ≤ ⊤ from le_top))
  have hb := X.isHughesFree_of_restrict L hv
  have hr := X.columnRank_of_isLinnell hu.1 (show L ≤ ⊤ from le_top)
    (X.isLinnell_of_isHughesFree hb) (X.isLinnell_of_isHughesFree hu) B
  exact (hV.comp_equiv e).2.2 (D.comp ι) m n B |>.trans_eq hr

theorem isLewin_of_cofinal
    (h : ∀ M : Subgroup G, M.FG → ∃ L : Subgroup G, M ≤ L ∧ IsLewin L) : IsLewin G := by
  have hh := isHughesFreeEmbeddable_of_cofinal (G := G) fun M hm => by
    obtain ⟨L, hl, hL⟩ := h M hm
    exact ⟨L, hl, hL.isHughesFreeEmbeddable⟩
  refine ⟨hh.1, fun K _ X => ?_⟩
  obtain ⟨U, hu⟩ := hh.2 K X
  exact ⟨U, hu, X.isUniversal_of_cofinal hu h⟩

theorem isLewin_of_locallyElliptic (T : TreeAction G)
    (hv : ∀ v : T.V, IsLewin (stabilizer G v))
    (hf : ∀ M : Subgroup G, M.FG → ∃ v : T.V, M ≤ stabilizer G v) :
    IsLewin G := by
  apply isLewin_of_cofinal
  intro M hm
  obtain ⟨v, h⟩ := hf M hm
  exact ⟨_, h, hv v⟩

theorem isHereditarilyHughesFreeEmbeddable_of_cofinal
    (h : ∀ M : Subgroup G, M.FG →
      ∃ L : Subgroup G, M ≤ L ∧ IsHereditarilyHughesFreeEmbeddable L) :
    IsHereditarilyHughesFreeEmbeddable G := by
  intro P
  apply isHughesFreeEmbeddable_of_cofinal
  intro M hm
  have hf : (M.map P.subtype).FG := by
    let _ : IsMulFG M := hm
    exact IsMulFG.of_surjective (P.subtype.subgroupMap M) (P.subtype.subgroupMap_surjective M)
  obtain ⟨L, hl, hL⟩ := h _ hf
  let f : M →* L := (P.subtype.comp M.subtype).codRestrict L fun x => hl ⟨x, x.2, rfl⟩
  have hinj : Function.Injective f := fun a b he =>
    Subtype.ext (Subtype.ext (congrArg (fun x : L => (x : G)) he))
  exact ⟨M, le_rfl, isHughesFreeEmbeddable_of_mulEquiv
    (MonoidHom.ofInjective hinj).symm (hL f.range)⟩

end B0192

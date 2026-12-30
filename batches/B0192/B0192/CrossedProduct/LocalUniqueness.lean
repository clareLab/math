module

public import B0192.CrossedProduct.DirectedUnion

@[expose] public section

namespace B0192.CrossedProduct

universe u

open Filter Matrix

variable {G K : Type u} [Group G] [DivisionRing K] (X : CrossedProduct K G)
  {M L : Subgroup G} {D : DivRep (X.sub L)}

theorem exists_restricted_linnell_of_le (hm : M ≤ L) (hd : X.IsLinnell L D) :
    ∃ B : DivRep ((X.restrict M).sub ⊤), (X.restrict M).IsLinnell ⊤ B ∧
      ∃ e : B.D →+* D.D, ∀ s : X.sub M,
        e (B.map (X.restrictTop M s)) = D.map (Subring.inclusion (X.sub_mono hm) s) := by
  have hh : (⊤ : Subgroup M).map M.subtype ≤ L := by
    rintro _ ⟨x, _, rfl⟩
    exact hm x.2
  have hv := X.isLinnell_restrictSub M ⊤ (X.isLinnell_coefficientRep hh hd)
  exact ⟨_, hv, (X.coefficientField D _).subtype, fun _ => rfl⟩

theorem columnRank_of_unique_restriction (hm : M ≤ L) (hd : X.IsLinnell L D)
    {B : DivRep ((X.restrict M).sub ⊤)}
    (hb : ∀ C : DivRep ((X.restrict M).sub ⊤), (X.restrict M).IsLinnell ⊤ C →
      ∃! e : B.D ≃+* C.D, ∀ x, e (B.map x) = C.map x)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) (X.sub M)) :
    columnRank (A.map (B.comp (X.restrictTop M)).map) =
      columnRank (A.map (D.map.comp (Subring.inclusion (X.sub_mono hm)))) := by
  obtain ⟨C, hc, e, he⟩ := X.exists_restricted_linnell_of_le hm hd
  obtain ⟨f, hf, _⟩ := hb C hc
  have hh : (A.map (B.comp (X.restrictTop M)).map).map (e.comp f.toRingHom) =
      A.map (D.map.comp (Subring.inclusion (X.sub_mono hm))) := by
    ext a b
    exact (congrArg e (hf _)).trans (he (A a b))
  exact (columnRank_map (e.comp f.toRingHom) _).symm.trans (congrArg columnRank hh)

theorem existsUnique_ringEquiv_of_fg
    (h : ∀ M : Subgroup G, M.FG → (X.restrict M).HasUniqueLinnell)
    {U V : DivRep (X.sub ⊤)} (hu : X.IsLinnell ⊤ U) (hv : X.IsLinnell ⊤ V) :
    ∃! e : U.D ≃+* V.D, ∀ s, e (U.map s) = V.map s := by
  classical
  refine DivRep.existsUnique_ringEquiv_of_rightRank_eq hu.2.1 hv.2.1 fun n A => ?_
  let H := fun s : Finset G => Subgroup.closure (s : Set G)
  have he : ∀ᶠ s in atTop, ∀ a b, (A a b).val ∈ X.sub (H s) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    exact X.eventually_mem_sub H eventually_mem_closure_finset _
  obtain ⟨s, hs⟩ := he.exists
  obtain ⟨B, _, hb⟩ := h (H s) ((Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩)
  let C : Matrix (Fin n) (Fin n) (X.sub (H s)) := Matrix.of fun a b => ⟨A a b, hs a b⟩
  exact (X.columnRank_of_unique_restriction le_top hu hb C).symm.trans
    (X.columnRank_of_unique_restriction le_top hv hb C)

theorem hasUniqueLinnell_of_fg
    (h : ∀ M : Subgroup G, M.FG → (X.restrict M).HasUniqueLinnell) :
    X.HasUniqueLinnell := by
  classical
  let l := Ultrafilter.of (atTop : Filter (Finset G))
  let H := fun s : Finset G => Subgroup.closure (s : Set G)
  choose W hw _ using fun s : Finset G =>
    h (H s) ((Subgroup.fg_iff _).mpr ⟨_, rfl, s.finite_toSet⟩)
  have hh (g : G) : ∀ᶠ s in l, g ∈ H s :=
    (eventually_mem_closure_finset g).filter_mono (Ultrafilter.of_le _)
  let S := fun s => ↥(X.sub (H s))
  let V := fun s => (W s).comp (X.restrictTop (H s))
  let b := fun s => RingHom.id (S s)
  let f := reducedHom (l : Filter (Finset G)) S (fun s => X.sub (H s)) b
    (X.eventually_mem_sub H hh)
  obtain ⟨U, hu, _, hr⟩ := exists_epic_of_ultraproduct l V f
  let D := U.comp (X.sub ⊤).subtype
  have he : D.IsEpic := by
    change Subfield.closure (Set.range (U.map.comp (X.sub ⊤).subtype)) = ⊤
    have hs : Function.Surjective (X.sub ⊤).subtype := fun x => ⟨⟨x, X.mem_sub_top x⟩, rfl⟩
    rw [RingHom.coe_comp, hs.range_comp]
    exact hu
  suffices hd : X.IsLinnell ⊤ D from
    ⟨D, hd, fun _ hv => X.existsUnique_ringEquiv_of_fg h hd hv⟩
  refine X.isLinnell_of_fg_coefficientRep he ?_
  intro M hm hfg
  obtain ⟨B, hb, hB⟩ := h M hfg
  refine X.isLinnell_coefficientRep_of_rank (X.isLinnell_of_restrict M hb) hm ?_
  intro n A
  let C : Matrix (Fin n) (Fin n) (∀ s, S s) := Matrix.of fun a d =>
    partialMap S (fun s => X.sub (H s)) b (A a d).val
  have hle := eventually_le_of_fg H hh hfg
  obtain ⟨s, hs, heq⟩ := (hle.and (hr n n (A.map (X.sub M).subtype) C rfl)).exists
  have hc : C.map (Pi.evalRingHom S s) = A.map (Subring.inclusion (X.sub_mono hs)) := by
    ext x y : 1
    exact partialMap_apply S (fun s => X.sub (H s)) b _ s (X.sub_mono hs (A x y).2)
  rw [hc] at heq
  exact (X.columnRank_of_unique_restriction hs (X.isLinnell_of_restrict _ (hw s)) hB A).trans heq

end B0192.CrossedProduct

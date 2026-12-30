module

public import B0192.Descent.LocalCombination

public section

namespace B0192.CrossedProduct

universe u

variable {G H K : Type u} [Group G] [Group H] [DivisionRing K]
  (X : CrossedProduct K G) (Y : CrossedProduct K H)

theorem isLinnell_transfer (e : G ≃* H) (f : X.sub ⊤ ≃+* Y.sub ⊤)
    (hu : ∀ g : (⊤ : Subgroup G), f (X.subUnit ⊤ g) =
      Y.subUnit ⊤ ⟨e g.val, Subgroup.mem_top _⟩)
    (hs : ∀ (L : Subgroup H) (a : X.sub ⊤),
      a.val ∈ X.sub (L.comap e.toMonoidHom) ↔ (f a).val ∈ Y.sub L)
    {i : DivRep (Y.sub ⊤)} (hi : Y.IsLinnell ⊤ i) :
    X.IsLinnell ⊤ (i.comp f.toRingHom) := by
  refine ⟨hi.1.comp f.injective, ?_, ?_⟩
  · change Subfield.closure (Set.range (i.map ∘ f)) = ⊤
    rw [f.surjective.range_comp]
    exact hi.2.1
  intro M _ n g hg
  let L := M.map e.toMonoidHom
  have he : L.comap e.toMonoidHom = M := Subgroup.comap_map_eq_self_of_injective e.injective _
  let b (j) : (⊤ : Subgroup H) := ⟨e (g j).val, Subgroup.mem_top _⟩
  have hb (j k) (h : (b j : H) * (b k : H)⁻¹ ∈ L) : j = k := by
    apply hg
    rw [← he, Subgroup.mem_comap]
    change e (_ * _⁻¹) ∈ L
    rw [map_mul, map_inv]
    exact h
  have hc : X.coefficientField (i.comp f.toRingHom) M = Y.coefficientField i L := by
    unfold coefficientField
    congr 1
    rw [← he]
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨f a, (hs L a).mp ha, rfl⟩
    rintro ⟨a, ha, rfl⟩
    obtain ⟨z, rfl⟩ := f.surjective a
    exact ⟨z, (hs L z).mpr ha, rfl⟩
  have hv : (fun j => (i.comp f.toRingHom).map (X.subUnit ⊤ (g j))) =
      fun j => i.map (Y.subUnit ⊤ (b j)) := funext fun j => congrArg i.map (hu _)
  rw [hc, hv]
  exact hi.2.2 L le_top n b hb

theorem hasUniqueLinnell_of_relabel (e : H ≃* G) (h : (X.relabel e).HasUniqueLinnell) :
    X.HasUniqueLinnell := by
  have hb : Function.Bijective (X.relabelTop e) := by
    refine ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h :), fun y => ?_⟩
    exact ⟨⟨y.1, by rw [X.relabel_sub_top e]; exact y.2⟩, rfl⟩
  let f := RingEquiv.ofBijective (X.relabelTop e) hb
  have hv (a : (X.relabel e).sub ⊤) : (f.symm a).val = a.val :=
    congrArg Subtype.val (f.apply_symm_apply a)
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i.comp f.toRingHom, X.isLinnell_transfer (X.relabel e) e.symm f ?_ ?_ hi, ?_⟩
  · intro g
    apply Subtype.ext
    change (X.unit g.val : X.R) = X.unit (e (e.symm g.val))
    rw [e.apply_symm_apply]
  · intro L a
    have hl : L.comap e.symm.toMonoidHom = L.map e.toMonoidHom := by
      ext g
      rw [Subgroup.mem_map_equiv]
      rfl
    rw [hl, X.relabel_sub]
    exact Iff.rfl
  intro j hj
  have h' : (X.relabel e).IsLinnell ⊤ (j.comp f.symm.toRingHom) := by
    apply (X.relabel e).isLinnell_transfer X e f.symm _ _ hj
    · intro g
      exact Subtype.ext (hv _)
    intro L a
    rw [X.relabel_sub, hv, Subgroup.map_comap_eq_self_of_surjective e.surjective]
    exact Iff.rfl
  obtain ⟨d, hd, hu⟩ := he _ h'
  refine ⟨d, fun a => ?_, fun c hc => hu c ?_⟩
  · exact (hd (f a)).trans (congrArg j.map (f.symm_apply_apply a))
  intro a
  exact (congrArg (fun z => c (i.map z)) (f.apply_symm_apply a).symm).trans (hc (f.symm a))

end B0192.CrossedProduct

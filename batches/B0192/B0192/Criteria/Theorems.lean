module

public import B0192.Criteria.Direction
public import B0192.Criteria.CompactRepresentation
public import B0192.Criteria.FreeDecomposition
public import B0192.Criteria.DiskAttachment

public section

namespace B0192

universe u

theorem directionCriterion : DirectionCriterion.{u} := by
  intro G K _ _ X L i
  have hd {H : Subgroup L} (t : H) :
      X.degree L (X.lift L t.val) ∈ H := by
    rw [X.degree_lift]
    exact t.2
  have he {H : Subgroup L} (t : H) :
      (⟨X.degree L (X.lift L t.val), hd t⟩ : H) = t :=
    Subtype.ext (X.degree_lift L t.val)
  constructor
  · intro hi
    refine ⟨hi.2.2.1, fun H hn hf => ?_⟩
    obtain ⟨χ, hs⟩ := hi.1 H hn hf
    obtain ⟨t, ht⟩ := hs (Multiplicative.ofAdd 1)
    refine ⟨χ, t, ht, ?_⟩
    rw [← X.unitClosure_map_subtype i, linearIndependent_iff']
    intro S c hz j hj
    have hp := X.isFinitelyPowerIndependent_of_isHughesFree hi H hn hf χ hs
      (X.lift L t.val) (hd t) (by rw [he t, ht])
    refine Subtype.ext (hp S (fun n => (c n : i.D)) (fun n => (c n).2) ?_ j hj)
    rw [← hz]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (c n : i.D) * (X.unitHom i (X.lift L t.val ^ n) : i.D) =
      (c n : i.D) * i.map (X.subUnit L t.val) ^ n
    rw [map_zpow, Units.val_zpow_eq_zpow_val, X.coe_unitHom_lift]
  rintro ⟨hi, h⟩
  have hc : HasPowerIndependentCharacters (X.degree L) (X.unitHom i) := by
    intro H hf hn
    obtain ⟨χ, t, ht, hl⟩ := h H hn hf
    rw [← X.unitClosure_map_subtype i] at hl
    have hs : Function.Surjective χ := fun z => ⟨t ^ Multiplicative.toAdd z, by
      rw [map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
    refine ⟨χ, hs, isPowerIndependentAlong_of_linearIndependent
      (s := X.lift L t.val) (hd t) ?_ hl⟩
    rw [he t, ht]
  refine X.isHughesFree_of_isLinnell ?_ (X.isLinnell_of_powerIndependentCharacters hi hc)
  intro H hn hf
  obtain ⟨χ, hs, _⟩ := hc H hf hn
  exact ⟨χ, hs⟩


theorem compactDivisionRepresentation : CompactDivisionRepresentation.{u} := by
  intro X _ o
  refine ⟨?_, exists_injective_of_compact⟩
  rintro ⟨D, _, ρ, hρ⟩ C ho _
  exact ⟨D, inferInstance, ρ.comp (FundamentalInclusion.ambient ho), fun _ _ he => hρ he⟩

theorem indecomposableCoverDescent : IndecomposableCoverDescent.{u} := by
  intro X _ _ _ _ o K _ hm ht hc h
  obtain ⟨D, _, ρ, hr⟩ := (compactDivisionRepresentation X o).mpr hc
  have hu (H : Type u) [Group H] [IsMulFG H] [Nontrivial H]
      (i : H →* FundamentalGroup X o) (hi : Function.Injective i)
      (hind : IsFreelyIndecomposable H) :
      IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H := by
    obtain ⟨E, t, p, e, hp, he, _, _, hE, _, ⟨d⟩⟩ := hm.exists_cover o i.range
    let _ := t
    let _ := hE
    let a := d.trans (MonoidHom.ofInjective hi).symm
    have hf : IsMulFG (FundamentalGroup E e) :=
      IsMulFG.of_surjective a.symm.toMonoidHom a.symm.surjective
    refine virtualIndicability_and_linnell_of_equiv a
      (h E p e hp he a.symm.injective.nontrivial hf ?_)
    rintro A B _ _ _ _ ⟨b⟩
    exact hind A B ⟨b.trans a⟩
  have hv (H : Subgroup (FundamentalGroup X o)) (hf : H.FG) :
      IsVirtuallyLocallyIndicable H ∧ HasLinnellDivisionRings K H := by
    let _ : IsMulFG H := hf
    exact virtualIndicability_and_linnell_of_indecomposable ht ρ hr hu _
      H H.subtype H.subtype_injective le_rfl
  exact ⟨hv, fun Y => Y.hasUniqueLinnell_of_fg fun H hf => (hv H hf).2 (Y.restrict H)⟩


theorem diskAttachmentCoherence : DiskAttachmentCoherence.{u} := by
  intro X d h x H k _
  obtain ⟨ι, ⟨e⟩⟩ := h
  have hc := PolygonalComplex.coherent_presentation_insert (X := X) {d}ᶜ d e k
  have hu : insert d ({d}ᶜ : Set X.D) = Set.univ := by
    ext a
    simp only [Set.mem_insert_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    exact Classical.em _
  rw [hu] at hc
  exact isCoherent_groupAlgebra_of_left k (isLeftCoherent_groupAlgebra_subgroup H
    (isLeftCoherent_groupAlgebra_subgroup (X.loops Set.univ x) hc.1))


end B0192

module

public import B0192.GraphRing.Restriction

@[expose] public section

namespace B0192.CrossedProduct

universe u

open MulAction

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G) (N : Subgroup G)

theorem isLinnell_restrictSub (L : Subgroup N) {D : DivRep (X.sub (L.map N.subtype))}
    (hd : X.IsLinnell _ D) :
    (X.restrict N).IsLinnell L (D.comp (X.restrictSub N L)) := by
  let e := L.equivMapOfInjective N.subtype N.subtype_injective
  refine ⟨hd.1.comp (X.restrictSub_bijective N L).1, ?_, ?_⟩
  · change Subfield.closure (Set.range (D.map.comp (X.restrictSub N L))) = ⊤
    rw [RingHom.coe_comp, (X.restrictSub_bijective N L).2.range_comp]
    exact hd.2.1
  intro M hm n g hg
  have hh := hd.2.2 (M.map N.subtype) (Subgroup.map_mono hm) n (fun j => e (g j)) (by
    rintro a b ⟨x, hx, he⟩
    exact hg _ _ (show (g a : N) * (g b : N)⁻¹ ∈ M from
      (show x = (g a : N) * (g b : N)⁻¹ from Subtype.ext he) ▸ hx))
  have he : (X.restrict N).coefficientField (D.comp (X.restrictSub N L)) M =
      X.coefficientField D (M.map N.subtype) := by
    unfold coefficientField
    congr 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨X.restrictSub N L s, (X.mem_restrict_sub_iff N M s.val).mp hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨y, rfl⟩ := (X.restrictSub_bijective N L).2 s
      exact ⟨y, (X.mem_restrict_sub_iff N M y.val).mpr hs, rfl⟩
  rw [he]
  exact hh

theorem isLinnell_of_restrict {D : DivRep ((X.restrict N).sub ⊤)}
    (hd : (X.restrict N).IsLinnell ⊤ D) :
    X.IsLinnell N (D.comp (X.restrictTop N)) := by
  refine ⟨hd.1.comp (X.restrictTop_bijective N).1, ?_, ?_⟩
  · change Subfield.closure (Set.range (D.map.comp (X.restrictTop N))) = ⊤
    rw [RingHom.coe_comp, (X.restrictTop_bijective N).2.range_comp]
    exact hd.2.1
  intro M hm n g hg
  have hh := hd.2.2 (M.subgroupOf N) le_top n (fun j => ⟨g j, Subgroup.mem_top _⟩)
    (fun a b h => hg a b (Subgroup.mem_subgroupOf.mp h))
  have hv (s : X.sub N) : s ∈ (X.restrict N).sub (M.subgroupOf N) ↔ (s : X.R) ∈ X.sub M := by
    rw [X.mem_restrict_sub_iff, Subgroup.map_subgroupOf_eq_of_le hm]
  have he : X.coefficientField (D.comp (X.restrictTop N)) M =
      (X.restrict N).coefficientField D (M.subgroupOf N) := by
    unfold coefficientField
    congr 1
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨X.restrictTop N s, (hv s).mpr hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.val, (hv s.val).mp hs, rfl⟩
  rw [he]
  exact hh

theorem isLinnell_restrictVertex (T : TreeAction G)
    (i : ∀ v : T.V, DivRep (X.sub (stabilizer G v)))
    (hi : ∀ v, X.IsLinnell _ (i v)) (v : (T.restrict N).V) :
    (X.restrict N).IsLinnell _ (X.restrictVertex N T i v) :=
  X.isLinnell_restrictSub N _ (X.isLinnell_coefficientRep _ (hi v))

end B0192.CrossedProduct

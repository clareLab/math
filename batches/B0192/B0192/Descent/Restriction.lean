module

public import B0192.Restriction

@[expose] public section

namespace B0192.CrossedProduct

universe u

variable {K G : Type u} [DivisionRing K] [Group G] (X : CrossedProduct K G)
  {L M : Subgroup G} (i : DivRep (X.sub L))

def coefficientRep (h : M ≤ L) : DivRep (X.sub M) :=
  ⟨X.coefficientField i M, (i.map.comp (Subring.inclusion (X.sub_mono h))).codRestrict
    (X.coefficientField i M) fun x =>
      Subfield.subset_closure ⟨Subring.inclusion (X.sub_mono h) x, x.2, rfl⟩⟩

theorem coefficientRep_apply (h : M ≤ L) (x : X.sub M) :
    ((X.coefficientRep i h).map x : X.coefficientField i M) =
      ⟨i.map (Subring.inclusion (X.sub_mono h) x),
        Subfield.subset_closure ⟨_, x.2, rfl⟩⟩ := rfl

theorem isEpic_coefficientRep (h : M ≤ L) : (X.coefficientRep i h).IsEpic := by
  let F := X.coefficientField i M
  let S := Subfield.closure (Set.range (X.coefficientRep i h).map)
  have hle : F ≤ S.map F.subtype := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Subfield.mem_map.2 ⟨(X.coefficientRep i h).map ⟨s, hs⟩,
      Subfield.subset_closure ⟨_, rfl⟩, rfl⟩
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, hy, hyx⟩ := Subfield.mem_map.1 (hle x.2)
  exact (show y = x from Subtype.ext hyx) ▸ hy

theorem coefficientField_coefficientRep_le (h : M ≤ L) (N : Subgroup G) :
    X.coefficientField (X.coefficientRep i h) N ≤
      (X.coefficientField i N).comap (X.coefficientField i M).subtype := by
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  exact Subfield.subset_closure ⟨Subring.inclusion (X.sub_mono h) s, hs, rfl⟩

variable {i}

theorem isLinnell_coefficientRep (h : M ≤ L) (hi : X.IsLinnell L i) :
    X.IsLinnell M (X.coefficientRep i h) := by
  refine ⟨?_, X.isEpic_coefficientRep i h, ?_⟩
  · intro a b hab
    have he : i.map (Subring.inclusion (X.sub_mono h) a) =
        i.map (Subring.inclusion (X.sub_mono h) b) := congrArg Subtype.val hab
    have he' := congrArg Subtype.val (hi.1 he)
    exact Subtype.ext he'
  intro N hN n s hs
  have hind := hi.2.2 N (hN.trans h) n (fun a => Subgroup.inclusion h (s a)) hs
  rw [Fintype.linearIndependent_iff] at hind ⊢
  intro c hc a
  let F := X.coefficientField i M
  let d : Fin n → X.coefficientField i N := fun b =>
    ⟨F.subtype (c b).val, X.coefficientField_coefficientRep_le i h N (c b).2⟩
  have hz := hind d (by
    have he := congrArg F.subtype hc
    erw [map_sum, map_zero] at he
    rw [← he]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (map_mul F.subtype (c b).val ((X.coefficientRep i h).map (X.subUnit M (s b)))).symm) a
  exact Subtype.ext (Subtype.ext (show (d a).val = (0 : i.D) from congrArg Subtype.val hz))

theorem linnellRestriction : LinnellRestriction.{u} := by
  intro G K _ _ Y L M i h hi
  refine ⟨Y.coefficientRep i h, Y.isLinnell_coefficientRep h hi,
    (Y.coefficientField i M).subtype, fun s t e => ?_⟩
  exact congrArg i.map (Subtype.ext e)

end B0192.CrossedProduct

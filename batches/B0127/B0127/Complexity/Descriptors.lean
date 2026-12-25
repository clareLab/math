module

public import B0127.Complexity.Enumeration
public import B0127.Complexity.PiTwo

@[expose] public section

namespace B0127

open B0060.Statements Primrec

namespace Statements.StructCode

variable (c : StructCode)

def forbidDescs (R : ℕ) : List RelDesc :=
  (allLists c.eltCodes (c.relArity R)).flatMap fun ts =>
    (allLists (List.range c.size) (c.relArity R)).map fun ss => .inr (.inr (.inl (R, ts, ss)))

def commDescs (R : ℕ) : List RelDesc :=
  (allLists c.eltCodes (c.relArity R)).flatMap fun ts =>
    (List.range (c.relArity R)).flatMap fun i => (List.range (c.relArity R)).flatMap fun j =>
      (List.range c.size).flatMap fun a => (List.range c.size).map fun b =>
        .inr (.inr (.inr (R, ts, i, j, a, b)))

def descCandidates : List RelDesc :=
  c.genCodes.map .inl ++ c.eltCodes.map (fun l => .inr (.inl l)) ++
    (List.range c.rels.length).flatMap fun R => c.forbidDescs R ++ c.commDescs R

def descList (orac : Bool) : List RelDesc := c.descCandidates.filter (c.validDescB orac)

variable {c}

theorem validDesc_of_mem_descList {orac : Bool} {d : RelDesc} (h : d ∈ c.descList orac) :
    c.ValidDesc orac d :=
  (c.validDescB_iff orac d).mp (List.mem_filter.mp h).2

theorem mem_descList {orac : Bool} {d : RelDesc} (hd : c.ValidDesc orac d)
    (hg : ∀ g, d = .inl g → c.IsGenCode g) : d ∈ c.descList orac := by
  refine List.mem_filter.mpr ⟨?_, (c.validDescB_iff orac d).mpr hd⟩
  rcases d with g | l | ⟨R, ts, ss⟩ | ⟨R, ts, i, j, a, b⟩
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨g, (c.mem_genCodes).mpr (hg g rfl), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨l, (c.mem_eltCodes).mpr hd, rfl⟩))
  · obtain ⟨hR, hss, hlt, -⟩ := hd
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨R, List.mem_range.mpr hR.1,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨ts, ?_, List.mem_map.mpr ⟨ss, ?_, rfl⟩⟩)⟩)
    · exact mem_allLists.mpr ⟨hR.2.1, fun t ht => (c.mem_eltCodes).mpr (hR.2.2.1 t ht)⟩
    · exact mem_allLists.mpr ⟨hss, fun a ha => List.mem_range.mpr (hlt a ha)⟩
  · obtain ⟨-, hR, hi, hj, ha, hb⟩ := hd
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨R, List.mem_range.mpr hR.1,
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨ts, ?_, ?_⟩)⟩)
    · exact mem_allLists.mpr ⟨hR.2.1, fun t ht => (c.mem_eltCodes).mpr (hR.2.2.1 t ht)⟩
    · exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨j,
        List.mem_range.mpr hj, List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
          List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩⟩⟩⟩

theorem primrec_forbidDescs : Primrec₂ forbidDescs := by
  have hc := (fst : Primrec fun y : StructCode × ℕ => y.1)
  have hR := (snd : Primrec fun y : StructCode × ℕ => y.2)
  have hA := primrec_relArity.comp hc hR
  exact (list_flatMap (primrec_allLists.comp (primrec_eltCodes.comp hc) hA)
    (list_map (primrec_allLists.comp (list_range.comp (primrec_size.comp (hc.comp fst)))
      (hA.comp fst)) (sumInr.comp (sumInr.comp (sumInl.comp (Primrec.pair (hR.comp (fst.comp fst))
        (Primrec.pair (snd.comp fst) snd))))).to₂).to₂).of_eq fun _ => rfl

theorem primrec_commDescs : Primrec₂ commDescs := by
  have hc := (fst : Primrec fun y : StructCode × ℕ => y.1)
  have hR := (snd : Primrec fun y : StructCode × ℕ => y.2)
  have hA := primrec_relArity.comp hc hR
  have hS := primrec_size.comp hc
  refine (list_flatMap (primrec_allLists.comp (primrec_eltCodes.comp hc) hA)
    (list_flatMap (list_range.comp (hA.comp fst)) (list_flatMap
      (list_range.comp (hA.comp (fst.comp fst))) (list_flatMap
        (list_range.comp (hS.comp (fst.comp (fst.comp fst)))) (list_map
          (list_range.comp (hS.comp (fst.comp (fst.comp (fst.comp fst)))))
          (sumInr.comp (sumInr.comp (sumInr.comp (Primrec.pair
            (hR.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
            (Primrec.pair (snd.comp (fst.comp (fst.comp (fst.comp fst))))
              (Primrec.pair (snd.comp (fst.comp (fst.comp fst)))
                (Primrec.pair (snd.comp (fst.comp fst)) (Primrec.pair (snd.comp fst)
                  snd)))))))).to₂).to₂).to₂).to₂).to₂).of_eq fun _ => rfl

theorem primrec_descCandidates : Primrec descCandidates :=
  (list_append.comp (list_append.comp (list_map primrec_genCodes (sumInl.comp snd).to₂)
    (list_map primrec_eltCodes (sumInr.comp (sumInl.comp snd)).to₂))
    (list_flatMap (list_range.comp (list_length.comp primrec_rels))
      (list_append.comp (primrec_forbidDescs.comp fst snd)
        (primrec_commDescs.comp fst snd)).to₂)).of_eq fun _ => rfl

theorem filter_eq_flatMap_ite {α : Type} (p : α → Bool) (l : List α) :
    l.filter p = l.flatMap fun a => if p a = true then [a] else [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons, ih]
    by_cases h : p a = true
    · rw [ite_eq_left h, ite_eq_left h]
      rfl
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

theorem primrec_descList (orac : Bool) : Primrec fun c : StructCode => c.descList orac := by
  have hp : PrimrecPred fun y : StructCode × RelDesc => y.1.validDescB orac y.2 = true :=
    Primrec.primrecPred ((primrec_validDescB orac).comp fst snd)
  exact (list_flatMap primrec_descCandidates (Primrec.ite hp (list_cons.comp snd (const []))
    (const [])).to₂).of_eq fun c => by rw [descList, filter_eq_flatMap_ite]

end Statements.StructCode

end B0127

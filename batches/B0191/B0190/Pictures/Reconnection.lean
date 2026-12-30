module

public import B0190.Pictures.DipoleSites

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

namespace Removal

variable {Δ : Diagram P G a b} {i j : Fin Δ.cells} (D : Removal Δ i j)

def exitSite (s : Site (P.sourceWord a D.rule)) : Site (P.sourceWord a Δ.rule) :=
  if h : (Δ.edge (D.source s)).val.1 = some i then
    ⟨(some j, (Δ.edge (D.source s)).val.2), by
      have hk := (Δ.edge (D.source s)).property
      rw [h] at hk
      change _ < (P.output (Δ.rule j)).length
      rwa [D.outer]⟩
  else D.source s

theorem exitSite_of_ne (s : Site (P.sourceWord a D.rule))
    (h : (Δ.edge (D.source s)).val.1 ≠ some i) : D.exitSite s = D.source s := by
  simp [exitSite, h]

theorem exitSite_of_eq (s : Site (P.sourceWord a D.rule))
    (h : (Δ.edge (D.source s)).val.1 = some i) :
    (D.exitSite s).val = (some j, (Δ.edge (D.source s)).val.2) := by
  simp [exitSite, h]

theorem exitSite_injective : Function.Injective D.exitSite := by
  intro s t h
  have he := congrArg Subtype.val h
  by_cases hs : (Δ.edge (D.source s)).val.1 = some i
  · rw [D.exitSite_of_eq _ hs] at he
    by_cases ht : (Δ.edge (D.source t)).val.1 = some i
    · rw [D.exitSite_of_eq _ ht] at he
      have he₂ := congrArg Prod.snd he
      exact D.source_injective (Δ.edge.injective (Subtype.ext
        (Prod.ext (hs.trans ht.symm) he₂)))
    · rw [D.exitSite_of_ne _ ht] at he
      exact ((D.excludes t.val.1).2 (congrArg Prod.fst he.symm)).elim
  · rw [D.exitSite_of_ne _ hs] at he
    by_cases ht : (Δ.edge (D.source t)).val.1 = some i
    · rw [D.exitSite_of_eq _ ht] at he
      exact ((D.excludes s.val.1).2 (congrArg Prod.fst he)).elim
    · rw [D.exitSite_of_ne _ ht] at he
      exact D.source_injective (Subtype.ext he)

theorem mem_target_exitSite (s : Site (P.sourceWord a D.rule)) :
    Δ.edge (D.exitSite s) ∈ Set.range D.target := by
  by_cases h : (Δ.edge (D.source s)).val.1 = some i
  · have hj : (D.exitSite s).val.1 = some j := congrArg Prod.fst (D.exitSite_of_eq s h)
    apply D.mem_target
    · exact fun hi => (Nat.lt_asymm D.lt (D.increasing _ j i hj hi))
    · exact fun hk => (Nat.ne_of_lt D.lt) (congrArg D.height (Option.some.inj
        (((D.edge_middle_iff _).mp hk).symm.trans hj)))
  · rw [D.exitSite_of_ne _ h]
    exact D.mem_target _ h (fun hj => (D.excludes s.val.1).1 ((D.edge_middle_iff _).mp hj))

theorem exists_exitSite (t : Site (P.targetWord b D.rule)) :
    ∃ s, Δ.edge (D.exitSite s) = D.target t := by
  obtain ⟨u, hu⟩ := Δ.edge.surjective (D.target t)
  have he : u.val.1 ≠ some i := by
    rw [ne_eq, ← D.edge_middle_iff u, hu]
    exact (D.excludes t.val.1).2
  by_cases h : u.val.1 = some j
  · have hk := u.property
    rw [h] at hk
    let p : Site (P.targetWord b Δ.rule) := ⟨(some i, u.val.2), by
      change u.val.2 < (P.input (Δ.rule i)).length
      rwa [← D.outer]⟩
    obtain ⟨v, hv⟩ := Δ.edge.surjective p
    have hl : v.val.1 ≠ some i := fun hi =>
      (Nat.lt_irrefl _) (D.increasing v i i hi (by rw [hv]))
    have hr : v.val.1 ≠ some j := fun hj =>
      (Nat.lt_asymm D.lt (D.increasing v j i hj (by rw [hv])))
    obtain ⟨s, rfl⟩ := D.mem_source v hl hr
    refine ⟨s, ?_⟩
    have hs : (D.exitSite s).val = u.val := by
      rw [D.exitSite_of_eq _ (by rw [hv]), hv]
      exact Prod.ext h.symm rfl
    rw [Subtype.ext hs, hu]
  · obtain ⟨s, rfl⟩ := D.mem_source u he h
    refine ⟨s, ?_⟩
    have hs : (Δ.edge (D.source s)).val.1 ≠ some i := by
      rw [hu]
      exact (D.excludes t.val.1).1
    rw [D.exitSite_of_ne _ hs, hu]

def edge : Site (P.sourceWord a D.rule) ≃ Site (P.targetWord b D.rule) :=
  Equiv.ofBijective (fun s => (D.mem_target_exitSite s).choose) (by
    constructor
    · intro s t h
      exact D.exitSite_injective (Δ.edge.injective
        (((D.mem_target_exitSite s).choose_spec).symm.trans
        ((congrArg D.target h).trans (D.mem_target_exitSite t).choose_spec)))
    · intro t
      obtain ⟨s, hs⟩ := D.exists_exitSite t
      exact ⟨s, D.target_injective ((D.mem_target_exitSite s).choose_spec.trans hs)⟩)

theorem target_edge (s : Site (P.sourceWord a D.rule)) :
    D.target (D.edge s) = Δ.edge (D.exitSite s) :=
  (D.mem_target_exitSite s).choose_spec

end Removal

end Diagram

end

end B0190.Statements

module

public import B0196.Pictures.Recast

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)] {a b : List α}

theorem label_eq_one (Δ : Diagram P G a b) (t : Site (P.sourceWord a Δ.rule))
    (h : (Δ.label t).2 = 1) : Δ.label t = ⟨t.letter, 1⟩ := by
  have h1 := Δ.letter_label t
  generalize Δ.label t = q at h h1
  obtain ⟨x, g⟩ := q
  dsimp only at h h1
  subst h1
  rw [h]

theorem elementary_isomorphic (p s : List α) (r : P.Name × Bool)
    (Δ : Diagram P G (p ++ P.input r ++ s) (p ++ P.output r ++ s)) (hc : Δ.cells = 1)
    (hr : ∀ c, Δ.rule c = r) (hl : ∀ t, (Δ.label t).2 = 1)
    (he : ∀ t : Site (P.sourceWord (p ++ P.input r ++ s) Δ.rule),
      (t.1.1 = none → t.1.2 < p.length → (Δ.edge t).1 = (none, t.1.2)) ∧
      (t.1.1 = none → p.length ≤ t.1.2 → t.1.2 < p.length + (P.input r).length →
        (Δ.edge t).1.1.isSome ∧ (Δ.edge t).1.2 = t.1.2 - p.length) ∧
      (t.1.1 = none → p.length + (P.input r).length ≤ t.1.2 →
        (Δ.edge t).1 = (none, t.1.2 - (P.input r).length + (P.output r).length)) ∧
      (t.1.1.isSome → (Δ.edge t).1 = (none, p.length + t.1.2))) :
    (elementary p s P G r).Isomorphic Δ := by
  let e : Fin (elementary p s P G r).cells ≃ Fin Δ.cells := (finCongr hc).symm
  have hsub : Subsingleton (Fin Δ.cells) := by rw [hc]; infer_instance
  refine ⟨e, fun c => hr _, ?_⟩
  rintro ⟨⟨o, i⟩, hi⟩ ⟨⟨o', i'⟩, hi'⟩ ht
  injection ht with h1 h2
  subst o'
  subst i'
  dsimp only at hi' ⊢
  have hletter : Site.letter (⟨(o.map e, i), hi'⟩ : Site (P.sourceWord (p ++ P.input r ++ s)
      Δ.rule)) = Site.letter (⟨(o, i), hi⟩ : Site (P.sourceWord (p ++ P.input r ++ s)
        (elementary p s P G r).rule)) := by
    cases o with
    | none => rfl
    | some c =>
      simp only [Site.letter, Option.map_some, Presentation.sourceWord]
      simp only [hr]
      rfl
  refine ⟨?_, ?_⟩
  · cases o with
    | none =>
      have hi0 : i < p.length + (P.input r).length + s.length := by
        change i < (p ++ P.input r ++ s).length at hi
        simp only [List.length_append] at hi
        omega
      obtain ⟨h1, h2, h3, _⟩ := he ⟨(none, i), hi'⟩
      dsimp only at h1 h2 h3
      change (Δ.edge ⟨(none, i), hi'⟩).1 = ((elementaryEdge p (P.input r) (P.output r) s
        ⟨(none, i), by simpa only [siteWord, List.length_append] using hi0⟩).1.1.map e,
        (elementaryEdge p (P.input r) (P.output r) s
        ⟨(none, i), by simpa only [siteWord, List.length_append] using hi0⟩).1.2)
      by_cases ha : i < p.length
      · rw [h1 rfl ha]
        simp only [elementaryEdge, ha, dite_true]
        rfl
      by_cases hb : i < p.length + (P.input r).length
      · obtain ⟨hs, hv⟩ := h2 rfl (by omega) hb
        obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hs
        simp only [elementaryEdge, ha, hb, dite_false, dite_true]
        exact Prod.ext (by rw [hc']; exact congrArg some (Subsingleton.elim _ _)) hv
      · rw [h3 rfl (by omega)]
        simp only [elementaryEdge, ha, hb, dite_false]
        rfl
    | some c =>
      obtain ⟨_, _, _, h4⟩ := he ⟨(some (e c), i), hi'⟩
      exact h4 rfl
  · rw [label_eq_one Δ _ (hl _), hletter]
    rfl

omit [∀ x, Group (G x)] in
theorem straight_isomorphic (Δ : Diagram P G a b) (σ : ℕ → ℕ) (hp : Δ.IsPermutation σ)
    (hg : Geometry.planar.Allows a.length σ) :
    ∃ (hb : a = b) (l : ∀ i, G (a.get i)), (recast (straight G P a l) rfl hb).Isomorphic Δ := by
  have hba : b = a := Δ.rearranges_of_isPermutation σ hp hg
  subst b
  refine ⟨rfl, fun i => cast (congrArg G (Δ.letter_label (Site.boundary _ i)))
    (Δ.label (Site.boundary _ i)).2, ?_⟩
  let e : Fin 0 ≃ Fin Δ.cells := (finCongr hp.1).symm
  refine ⟨e, fun c => Fin.elim0 c, ?_⟩
  rintro ⟨⟨o, i⟩, hi⟩ ⟨⟨o', i'⟩, hi'⟩ ht
  cases o with
  | some c => exact Fin.elim0 c
  | none =>
    injection ht with h1 h2
    subst o'
    subst i'
    have hi0 : i < a.length := hi
    refine ⟨?_, ?_⟩
    · rw [hp.2]
      change (none, σ i) = (none, i)
      rw [hg i hi0]
    · have key : ∀ q : (x : α) × G x, (h : q.1 = a.get ⟨i, hi0⟩) →
          q = ⟨a.get ⟨i, hi0⟩, cast (congrArg G h) q.2⟩ := by
        rintro ⟨x, g⟩ h
        change x = _ at h
        subst h
        rfl
      exact key _ (Δ.letter_label (Site.boundary _ ⟨i, hi0⟩))

end

end B0196

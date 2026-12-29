module

public import B0190.Pictures.Occurrences

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α V : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a : List α} (L : Diagram P G a a)

def extendSites [Inhabited V] {n : ℕ} {f : Option (Fin n) → List α} (x : Site f → V) :
    Values n V :=
  fun o i => if h : i < (f o).length then x ⟨(o, i), h⟩ else default

theorem extendSites_apply [Inhabited V] {n : ℕ} {f : Option (Fin n) → List α}
    (x : Site f → V) (s : Site f) : extendSites x s.val.1 s.val.2 = x s := by
  simp [extendSites, s.property]

abbrev Edge := Site (P.sourceWord a L.rule)

variable [Inhabited V] {L}

omit [∀ x, Group (G x)] in
theorem source_colours (c : V → L.EdgeColour) (x : L.Edge → V)
    (hx : ∀ s, c (x s) = (s, false)) (o : Option (Fin L.cells)) :
    L.colours c (row (extendSites x) o (P.sourceWord a L.rule o).length) = L.initialPattern o := by
  ext ⟨j, s, b⟩
  constructor
  · rintro ⟨i, he⟩
    let t : L.Edge := ⟨(o, i), i.isLt⟩
    change (i.val, c (extendSites x t.val.1 t.val.2)) = (j, s, b) at he
    rw [extendSites_apply, hx, Prod.mk.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨rfl, rfl⟩
  · rintro ⟨he, hb⟩
    change s.val = (o, j) at he
    change b = false at hb
    have hj : j < (P.sourceWord a L.rule o).length := by
      have hh := s.property
      rw [he] at hh
      exact hh
    refine ⟨⟨j, hj⟩, ?_⟩
    change (j, c (extendSites x o j)) = _
    rw [← (show s.val.1 = o from congrArg Prod.fst he),
      ← (show s.val.2 = j from congrArg Prod.snd he), extendSites_apply, hx, hb]

theorem target_colours (c : V → L.EdgeColour) (y : L.Edge → V)
    (hy : ∀ s, (c (y s)).1 = s ∧ ((c (y s)).2 = false ↔ (L.label s).2 = 1))
    (o : Option (Fin L.cells)) :
    L.colours c (row (extendSites (y ∘ L.edge.symm)) o (P.targetWord a L.rule o).length) =
      L.terminalPattern o := by
  ext ⟨j, s, b⟩
  constructor
  · rintro ⟨i, he⟩
    let t : Site (P.targetWord a L.rule) := ⟨(o, i), i.isLt⟩
    change (i.val, c (extendSites (y ∘ L.edge.symm) t.val.1 t.val.2)) = (j, s, b) at he
    rw [extendSites_apply, Function.comp_apply, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have hh := hy (L.edge.symm t)
    rw [he] at hh
    have hs : s = L.edge.symm t := hh.1
    refine ⟨?_, ?_⟩
    · change (L.edge s).val = (o, i.val)
      rw [hs, Equiv.apply_symm_apply]
    · change b = false ↔ (L.label s).2 = 1
      rw [hs]
      exact hh.2
  · rintro ⟨he, hb⟩
    change (L.edge s).val = (o, j) at he
    change b = false ↔ (L.label s).2 = 1 at hb
    have hj : j < (P.targetWord a L.rule o).length := by
      have hh := (L.edge s).property
      rw [he] at hh
      exact hh
    refine ⟨⟨j, hj⟩, ?_⟩
    change (j, c (extendSites (y ∘ L.edge.symm) o j)) = _
    rw [← (show (L.edge s).val.1 = o from congrArg Prod.fst he),
      ← (show (L.edge s).val.2 = j from congrArg Prod.snd he), extendSites_apply,
      Function.comp_apply, Equiv.symm_apply_apply]
    refine Prod.ext rfl (Prod.ext (hy s).1 ?_)
    have ht := (hy s).2.trans hb.symm
    change (c (y s)).2 = b
    cases h : (c (y s)).2 <;> cases b <;> simp_all

theorem coloured_of_edgeMap (c : V → L.EdgeColour) (x : L.Edge → V)
    (ρ : ∀ x, G x →* Equiv.Perm V)
    (hx : ∀ s, c (x s) = (s, false))
    (hy : ∀ s, let z := c ((ρ (L.label s).1 (L.label s).2).symm (x s))
      z.1 = s ∧ (z.2 = false ↔ (L.label s).2 = 1)) :
    ∃ u v, L.Coloured c u v ∧ ∀ s, v (L.edge s).val.1 (L.edge s).val.2 =
      (ρ (L.label s).1 (L.label s).2).symm (u s.val.1 s.val.2) := by
  let y (s : L.Edge) := (ρ (L.label s).1 (L.label s).2).symm (x s)
  refine ⟨extendSites x, extendSites (y ∘ L.edge.symm),
    ⟨source_colours c x hx, target_colours c y hy⟩, fun s => ?_⟩
  rw [extendSites_apply, extendSites_apply, Function.comp_apply, Equiv.symm_apply_apply]

end

end B0190.Statements.Diagram

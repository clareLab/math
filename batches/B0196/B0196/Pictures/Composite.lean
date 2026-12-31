module

public import B0190.Pictures.Associativity

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c : List α}

theorem incidence_of_composite_data {Δ : Diagram P G a b} {Γ : Diagram P G b c}
    {Θ : Diagram P G a c} (e : Fin Δ.cells ⊕ Fin Γ.cells ≃ Fin Θ.cells)
    (he : ∀ i, Θ.rule (e (.inl i)) = Δ.rule i) (he' : ∀ i, Θ.rule (e (.inr i)) = Γ.rule i)
    (ha : ∀ (s₁ : Site (P.sourceWord a Δ.rule)) (s : Site (P.sourceWord a Θ.rule)),
      s.1 = (s₁.1.1.map (e ∘ .inl), s₁.1.2) →
        ((Δ.edge s₁).1.1.isSome →
          (Θ.edge s).1 = ((Δ.edge s₁).1.1.map (e ∘ .inl), (Δ.edge s₁).1.2) ∧
            Θ.label s = Δ.label s₁) ∧
        ((Δ.edge s₁).1.1 = none → ∀ t : Site (P.sourceWord b Γ.rule),
          t.1 = (none, (Δ.edge s₁).1.2) →
            (Θ.edge s).1 = ((Γ.edge t).1.1.map (e ∘ .inr), (Γ.edge t).1.2) ∧
            ∃ (x : α) (g h : G x), Δ.label s₁ = ⟨x, g⟩ ∧ Γ.label t = ⟨x, h⟩ ∧
              Θ.label s = ⟨x, g * h⟩))
    (hb : ∀ (s₂ : Site (P.sourceWord b Γ.rule)) (s : Site (P.sourceWord a Θ.rule))
      (i : Fin Γ.cells), s₂.1.1 = some i → s.1 = (some (e (.inr i)), s₂.1.2) →
        (Θ.edge s).1 = ((Γ.edge s₂).1.1.map (e ∘ .inr), (Γ.edge s₂).1.2) ∧
          Θ.label s = Γ.label s₂)
    (u v : Fin Θ.cells → Colours G) (x z : Colours G) :
    Θ.Incidence u v x z ↔ ∃ y,
      Δ.Incidence (u ∘ e ∘ .inl) (v ∘ e ∘ .inl) x y ∧
      Γ.Incidence (u ∘ e ∘ .inr) (v ∘ e ∘ .inr) y z := by
  let D : Gluing Δ Γ := ⟨Θ.cells, e, Θ.rule, he, he'⟩
  let L := e ∘ Sum.inl
  let R := e ∘ Sum.inr
  have hp (s : Site (P.sourceWord a Δ.rule)) (y : Colours G)
      (hy : ∀ i : Fin b.length, y i =
        act (Γ.label (Site.boundary _ i)) (siteValues (v ∘ R) z
          (Γ.edge (Site.boundary _ i)).val.1 (Γ.edge (Site.boundary _ i)).val.2)) :
      act (Θ.label (D.source (.inl s))) (siteValues v z
        (Θ.edge (D.source (.inl s))).val.1 (Θ.edge (D.source (.inl s))).val.2) =
      act (Δ.label s) (siteValues (v ∘ L) y (Δ.edge s).val.1 (Δ.edge s).val.2) := by
    obtain ⟨h₁, h₂⟩ := ha s (D.source (.inl s)) rfl
    rcases (Δ.edge s).cases_boundary_cell with ⟨i, hi⟩ | ⟨i, hi⟩
    · let t := Site.boundary (P.sourceWord b Γ.rule) i
      obtain ⟨hw, q, j, k, hj, hk, hq⟩ := h₂ (by rw [hi]; rfl) t (by rw [hi]; rfl)
      rw [hw, hq, act_mul, ← hj, ← hk, hi]
      change act (Δ.label s) (act (Γ.label t)
          (siteValues v z ((Γ.edge t).val.1.map R) (Γ.edge t).val.2)) =
        act (Δ.label s) (y i)
      rw [hy i]
      have hv (o : Option (Fin Γ.cells)) :
          siteValues v z (o.map R) = siteValues (v ∘ R) z o := by cases o <;> rfl
      rw [hv]
    · obtain ⟨hw, hl⟩ := h₁ (by rw [hi]; rfl)
      rw [hw, hl, hi]
      rfl
  have hq (p : CellSite (P.sourceWord b Γ.rule)) :
      act (Θ.label (D.source (.inr p))) (siteValues v z
        (Θ.edge (D.source (.inr p))).val.1 (Θ.edge (D.source (.inr p))).val.2) =
      act (Γ.label (Site.cell p)) (siteValues (v ∘ R) z
        (Γ.edge (Site.cell p)).val.1 (Γ.edge (Site.cell p)).val.2) := by
    obtain ⟨hw, hl⟩ := hb (Site.cell p) (D.source (.inr p)) p.1 rfl rfl
    rw [hw, hl]
    cases (Γ.edge (Site.cell p)).val.1 <;> rfl
  have hu (s : Site (P.sourceWord a Δ.rule)) :
      siteValues u x (D.source (.inl s)).val.1 (D.source (.inl s)).val.2 =
        siteValues (u ∘ L) x s.val.1 s.val.2 := by
    change siteValues u x (s.val.1.map L) s.val.2 = _
    cases s.val.1 <;> rfl
  constructor
  · intro ht
    let y : Colours G := fun j =>
      if hj : j < b.length then
        let t := Site.boundary (P.sourceWord b Γ.rule) ⟨j, hj⟩
        act (Γ.label t) (siteValues (v ∘ R) z (Γ.edge t).val.1 (Γ.edge t).val.2)
      else ((none, 0), 1)
    have hy (i : Fin b.length) : y i =
        act (Γ.label (Site.boundary _ i)) (siteValues (v ∘ R) z
          (Γ.edge (Site.boundary _ i)).val.1 (Γ.edge (Site.boundary _ i)).val.2) := by
      simp [y]
      rfl
    refine ⟨y, fun s => (hu s).symm.trans ((ht _).trans (hp s y hy)), ?_⟩
    intro t
    rcases t.cases_boundary_cell with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hy i
    · exact (ht _).trans (hq i)
  · rintro ⟨y, h₁, h₂⟩ t
    obtain ⟨s | p, rfl⟩ := D.source.surjective t
    · exact (hu s).trans ((h₁ s).trans (hp s y (fun i => h₂ (Site.boundary _ i))).symm)
    · exact (h₂ (Site.cell p)).trans (hq p).symm

theorem incidence_gluing {Δ : Diagram P G a b} {Γ : Diagram P G b c} (d : Gluing Δ Γ)
    (u v : Fin d.cells → Colours G) (x z : Colours G) :
    d.composite.Incidence u v x z ↔ ∃ y,
      Δ.Incidence (u ∘ d.e ∘ .inl) (v ∘ d.e ∘ .inl) x y ∧
      Γ.Incidence (u ∘ d.e ∘ .inr) (v ∘ d.e ∘ .inr) y z := by
  refine incidence_of_composite_data (Θ := d.composite) d.e d.left d.right ?_ ?_ u v x z
  · intro s₁ s hs
    have he : s = d.source (.inl s₁) := Subtype.ext hs
    subst s
    rcases (Δ.edge s₁).cases_boundary_cell with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨by rw [hi]; simp [Site.boundary], ?_⟩
      intro _ t ht
      rw [hi] at ht
      have he : t = Site.boundary (P.sourceWord b Γ.rule) i := Subtype.ext ht
      subst t
      refine ⟨congrArg Subtype.val (d.edge_seam _ _ hi), ?_⟩
      change ∃ (x : α) (g h : G x), Δ.label s₁ = ⟨x, g⟩ ∧
        Γ.label (Site.boundary (P.sourceWord b Γ.rule) i) = ⟨x, h⟩ ∧
          d.label (d.source (.inl s₁)) = ⟨x, g * h⟩
      rw [d.label_seam _ _ hi]
      apply Gluing.product_eq
      rw [Γ.letter_label, Δ.letter_label, ← Δ.letter_edge, hi]
      rfl
    · rw [hi]
      exact ⟨fun _ => ⟨congrArg Subtype.val (d.edge_upper _ _ hi),
        d.label_upper _ _ hi⟩, fun h => nomatch h⟩
  · intro s₂ s i hi hs
    rcases s₂.cases_boundary_cell with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact nomatch hi
    obtain rfl := Option.some.inj hi
    have he : s = d.source (.inr j) := Subtype.ext hs
    subst s
    exact ⟨congrArg Subtype.val (d.edge_lower j), d.label_lower j⟩

theorem incidence_comp (Δ : Diagram P G a b) (Γ : Diagram P G b c)
    (u v : Fin (Δ.comp Γ).cells → Colours G) (x z : Colours G) :
    (Δ.comp Γ).Incidence u v x z ↔ ∃ y,
      Δ.Incidence (fun i => u (Fin.castAdd Γ.cells i)) (fun i => v (Fin.castAdd Γ.cells i)) x y ∧
      Γ.Incidence (fun i => u (Fin.natAdd Δ.cells i)) (fun i => v (Fin.natAdd Δ.cells i)) y z := by
  exact incidence_gluing (Gluing.ofPair Δ Γ) u v x z

theorem comp_rule_castAdd (Δ : Diagram P G a b) (Γ : Diagram P G b c) (i : Fin Δ.cells) :
    (Δ.comp Γ).rule (Fin.castAdd Γ.cells i) = Δ.rule i := by
  simp [comp, Gluing.composite, Gluing.ofPair]

theorem comp_rule_natAdd (Δ : Diagram P G a b) (Γ : Diagram P G b c) (i : Fin Γ.cells) :
    (Δ.comp Γ).rule (Fin.natAdd Δ.cells i) = Γ.rule i := by
  simp [comp, Gluing.composite, Gluing.ofPair]

theorem comp_cells (Δ : Diagram P G a b) (Γ : Diagram P G b c) :
    (Δ.comp Γ).cells = Δ.cells + Γ.cells := rfl

end

end B0196

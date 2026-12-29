module

public import B0190.Pictures.Incidence

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

variable {Δ : Diagram P G a b} {Γ : Diagram P G b c} {Θ : Diagram P G a c}

theorem IsComposite.incidence (h : Δ.IsComposite Γ Θ) :
    ∃ e : Fin Δ.cells ⊕ Fin Γ.cells ≃ Fin Θ.cells,
      (∀ i, Θ.rule (e (.inl i)) = Δ.rule i) ∧ (∀ j, Θ.rule (e (.inr j)) = Γ.rule j) ∧
      ∀ u v x z, Θ.Incidence u v x z ↔ ∃ y,
        Δ.Incidence (u ∘ e ∘ .inl) (v ∘ e ∘ .inl) x y ∧
        Γ.Incidence (u ∘ e ∘ .inr) (v ∘ e ∘ .inr) y z := by
  obtain ⟨e, he, he', ha, hb⟩ := h
  let D : Gluing Δ Γ := ⟨Θ.cells, e, Θ.rule, he, he'⟩
  refine ⟨e, he, he', ?_⟩
  intro u v x z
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

end Diagram

end

end B0190.Statements

module

public import B0190.Pictures.Frontiers
public import B0190.Pictures.Gluing

@[expose] public section

namespace B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a b c : List α}
  {Δ : Diagram P G a b} {Γ : Diagram P G b c} {Θ : Diagram P G a c}

structure CompositeSites (Δ : Diagram P G a b) (Γ : Diagram P G b c) (Θ : Diagram P G a c)
    [∀ x, Group (G x)] where
  cell : Fin Δ.cells ⊕ Fin Γ.cells ≃ Fin Θ.cells
  left : ∀ i, Θ.rule (cell (.inl i)) = Δ.rule i
  right : ∀ i, Θ.rule (cell (.inr i)) = Γ.rule i
  source : Site (P.sourceWord a Δ.rule) ⊕ CellSite (P.sourceWord b Γ.rule) ≃
    Site (P.sourceWord a Θ.rule)
  upper : ∀ s, (source (.inl s)).val = (s.val.1.map (cell ∘ .inl), s.val.2)
  lower : ∀ t, (source (.inr t)).val = (some (cell (.inr t.1)), t.2.val)
  internal : ∀ s i, Δ.edge s = Site.cell i →
    (Θ.edge (source (.inl s))).val = (some (cell (.inl i.1)), i.2.val) ∧
    Θ.label (source (.inl s)) = Δ.label s
  seam : ∀ s (j : Fin b.length), Δ.edge s = Site.boundary _ j →
    let t := Site.boundary (P.sourceWord b Γ.rule) j
    (Θ.edge (source (.inl s))).val =
      ((Γ.edge t).val.1.map (cell ∘ .inr), (Γ.edge t).val.2) ∧
    ∃ (x : α) (g h : G x), Δ.label s = ⟨x, g⟩ ∧ Γ.label t = ⟨x, h⟩ ∧
      Θ.label (source (.inl s)) = ⟨x, g * h⟩
  external : ∀ t, (Θ.edge (source (.inr t))).val =
      ((Γ.edge (Site.cell t)).val.1.map (cell ∘ .inr), (Γ.edge (Site.cell t)).val.2) ∧
    Θ.label (source (.inr t)) = Γ.label (Site.cell t)

variable [∀ x, Group (G x)]

theorem IsComposite.sites (h : Δ.IsComposite Γ Θ) : Nonempty (CompositeSites Δ Γ Θ) := by
  obtain ⟨e, hl, hr, hu, hv⟩ := h
  let d : Gluing Δ Γ := ⟨Θ.cells, e, Θ.rule, hl, hr⟩
  refine ⟨e, hl, hr, d.source, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · intro s i hi
    have hh := (hu s (d.source (.inl s)) rfl).1 (by rw [hi]; rfl)
    rw [hi] at hh
    exact hh
  · intro s j hj
    exact (hu s (d.source (.inl s)) rfl).2 (by rw [hj]; rfl) (Site.boundary _ j)
      (by rw [hj]; rfl)
  · intro t
    exact hv (Site.cell t) (d.source (.inr t)) t.1 rfl rfl

namespace CompositeSites

variable (e : CompositeSites Δ Γ Θ)

def first (i : Fin Δ.cells) := e.cell (.inl i)

def second (i : Fin Γ.cells) := e.cell (.inr i)

theorem first_injective : Function.Injective e.first :=
  fun _ _ h => Sum.inl.inj (e.cell.injective h)

theorem second_injective : Function.Injective e.second :=
  fun _ _ h => Sum.inr.inj (e.cell.injective h)

theorem disjoint (i j) : e.first i ≠ e.second j := fun h => nomatch e.cell.injective h

theorem upper_ready {S : Finset (Fin Δ.cells)} {i} (h : Δ.Ready S i) :
    Θ.Ready (S.image e.first) (e.first i) := by
  refine ⟨fun hi => h.1 ?_, ?_⟩
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    exact e.first_injective he ▸ hj
  intro w j hj hi
  have hn (o : Option (Fin Γ.cells)) : o.map (e.cell ∘ .inr) ≠ some (e.first i) := by
    rintro hh
    obtain ⟨k, _, hk⟩ := Option.map_eq_some_iff.mp hh
    exact e.disjoint i k hk.symm
  obtain ⟨s | t, rfl⟩ := e.source.surjective w
  · rw [e.upper] at hj
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hj
    rcases (Δ.edge s).cases_boundary_cell with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [(e.seam s t ht).1] at hi
      exact (hn _ hi).elim
    · rw [(e.internal s t ht).1] at hi
      have hh : t.1 = i := e.first_injective (Option.some.inj hi)
      exact Finset.mem_image_of_mem e.first (h.2 s k hk (by rw [ht, ← hh]; rfl))
  · rw [(e.external t).1] at hi
    exact (hn _ hi).elim

end CompositeSites

end

end B0190.Statements.Diagram

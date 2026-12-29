module

public import B0190.Pictures.Sites

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*}
  {a b c : List α} {Δ : Diagram P G a b} {Γ : Diagram P G b c}

structure Gluing (Δ : Diagram P G a b) (Γ : Diagram P G b c) where
  cells : ℕ
  e : Fin Δ.cells ⊕ Fin Γ.cells ≃ Fin cells
  rule : Fin cells → P.Name × Bool
  left : ∀ i, rule (e (.inl i)) = Δ.rule i
  right : ∀ i, rule (e (.inr i)) = Γ.rule i

namespace Gluing

def ofPair (Δ : Diagram P G a b) (Γ : Diagram P G b c) : Gluing Δ Γ where
  cells := Δ.cells + Γ.cells
  e := finSumFinEquiv
  rule := Sum.elim Δ.rule Γ.rule ∘ finSumFinEquiv.symm
  left i := by simp
  right i := by simp

variable (d : Gluing Δ Γ)

def source :
    Site (P.sourceWord a Δ.rule) ⊕ CellSite (P.sourceWord b Γ.rule) ≃
      Site (P.sourceWord a d.rule) :=
  Site.sumEquiv d.e
    (by rintro (_ | i); · rfl
        simp [Presentation.sourceWord, d.left])
    (by intro i; simp [Presentation.sourceWord, d.right])

def target :
    Site (P.targetWord c Γ.rule) ⊕ CellSite (P.targetWord b Δ.rule) ≃
      Site (P.targetWord c d.rule) :=
  Site.sumEquiv ((Equiv.sumComm _ _).trans d.e)
    (by rintro (_ | i); · rfl
        simp [Presentation.targetWord, d.right])
    (by intro i; simp [Presentation.targetWord, d.left])

def edge : Site (P.sourceWord a d.rule) ≃ Site (P.targetWord c d.rule) :=
  d.source.symm.trans ((Equiv.sumCongr Δ.edge (Equiv.refl _)).trans
    ((Site.seamEquiv (P.targetWord b Δ.rule) (P.sourceWord b Γ.rule) rfl).trans
      ((Equiv.sumCongr Γ.edge (Equiv.refl _)).trans d.target)))

theorem edge_upper (s : Site (P.sourceWord a Δ.rule)) (i : CellSite (P.targetWord b Δ.rule))
    (h : Δ.edge s = Site.cell i) :
    d.edge (d.source (.inl s)) = d.target (.inr i) := by
  simp only [edge, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, h]
  rfl

theorem edge_seam (s : Site (P.sourceWord a Δ.rule)) (i : Fin b.length)
    (h : Δ.edge s = Site.boundary _ i) :
    d.edge (d.source (.inl s)) = d.target (.inl (Γ.edge (Site.boundary _ i))) := by
  simp only [edge, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
    Sum.map_inl, h]
  rfl

theorem edge_lower (t : CellSite (P.sourceWord b Γ.rule)) :
    d.edge (d.source (.inr t)) = d.target (.inl (Γ.edge (Site.cell t))) := by
  simp only [edge, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem letter_edge (s : Site (P.sourceWord a d.rule)) : (d.edge s).letter = s.letter := by
  obtain ⟨s | t, rfl⟩ := d.source.surjective s
  · rcases (Δ.edge s).cases_boundary_cell with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [d.edge_seam s i hi]
      refine (Site.letter_map _ (by
        rintro (_ | j)
        · rfl
        simp [Presentation.targetWord, d.right]) _).trans ((Γ.letter_edge _).trans ?_)
      exact (congrArg Site.letter hi.symm).trans
        ((Δ.letter_edge s).trans (Site.letter_map _ (by
          rintro (_ | j)
          · rfl
          simp [Presentation.sourceWord, d.left]) _).symm)
    · rw [d.edge_upper s i hi]
      exact (Site.letter_mapCell _ (by
        simp [Presentation.targetWord, d.left]) _).trans ((congrArg Site.letter hi.symm).trans
        ((Δ.letter_edge s).trans (Site.letter_map _ (by
          rintro (_ | j)
          · rfl
          simp [Presentation.sourceWord, d.left]) _).symm))
  · rw [d.edge_lower]
    exact (Site.letter_map _ (by
      rintro (_ | j)
      · rfl
      simp [Presentation.targetWord, d.right]) _).trans
      ((Γ.letter_edge _).trans (Site.letter_mapCell _ (by
        simp [Presentation.sourceWord, d.right]) _).symm)

variable [∀ x, Group (G x)]

def product (p q : (x : α) × G x) : (x : α) × G x := by
  classical
  exact ⟨p.1, p.2 * (if h : q.1 = p.1 then h ▸ q.2 else 1)⟩

theorem product_eq (p q : (x : α) × G x) (h : q.1 = p.1) :
    ∃ (x : α) (g h : G x), p = ⟨x, g⟩ ∧ q = ⟨x, h⟩ ∧ product p q = ⟨x, g * h⟩ := by
  obtain ⟨x, g⟩ := p
  obtain ⟨y, k⟩ := q
  change y = x at h
  subst y
  exact ⟨x, g, k, rfl, rfl, by simp [product]⟩

def label (s : Site (P.sourceWord a d.rule)) : (x : α) × G x :=
  match d.source.symm s with
  | .inr t => Γ.label (Site.cell t)
  | .inl u =>
    match (Site.decomposition _).symm (Δ.edge u) with
    | .inl _ => Δ.label u
    | .inr i => product (Δ.label u) (Γ.label (Site.boundary _ i))

theorem label_upper (s : Site (P.sourceWord a Δ.rule)) (i : CellSite (P.targetWord b Δ.rule))
    (h : Δ.edge s = Site.cell i) : d.label (d.source (.inl s)) = Δ.label s := by
  simp only [label, Equiv.symm_apply_apply, h]
  rfl

theorem label_seam (s : Site (P.sourceWord a Δ.rule)) (i : Fin b.length)
    (h : Δ.edge s = Site.boundary _ i) :
    d.label (d.source (.inl s)) = product (Δ.label s) (Γ.label (Site.boundary _ i)) := by
  simp only [label, Equiv.symm_apply_apply, h]
  rfl

theorem label_lower (t : CellSite (P.sourceWord b Γ.rule)) :
    d.label (d.source (.inr t)) = Γ.label (Site.cell t) := by
  simp only [label, Equiv.symm_apply_apply]

theorem letter_label (s : Site (P.sourceWord a d.rule)) : (d.label s).1 = s.letter := by
  obtain ⟨s | t, rfl⟩ := d.source.surjective s
  · suffices (d.label (d.source (.inl s))).1 = (Δ.label s).1 from
      this.trans ((Δ.letter_label s).trans (Site.letter_map _ (by
        rintro (_ | j)
        · rfl
        simp [Presentation.sourceWord, d.left]) _).symm)
    rcases (Δ.edge s).cases_boundary_cell with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [d.label_seam s i hi]
      rfl
    · rw [d.label_upper s i hi]
  · rw [d.label_lower]
    exact (Γ.letter_label _).trans (Site.letter_mapCell _ (by
      simp [Presentation.sourceWord, d.right]) _).symm

end Gluing

end Diagram

end

end B0190.Statements

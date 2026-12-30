module

public import B0190.Pictures.Straight

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

abbrev Colour (G : α → Type*) := (Option ℕ × ℕ) × (∀ x, G x)

def coordinate (p : (x : α) × G x) : ∀ x, G x := by
  classical
  exact fun x => if h : p.1 = x then h ▸ p.2 else 1

def act (p : (x : α) × G x) (t : Colour G) : Colour G :=
  (t.1, coordinate p * t.2)

theorem act_mul (x : α) (g h : G x) (t : Colour G) :
    act ⟨x, g * h⟩ t = act ⟨x, g⟩ (act ⟨x, h⟩ t) := by
  have he : coordinate (G := G) ⟨x, g * h⟩ = coordinate ⟨x, g⟩ * coordinate ⟨x, h⟩ := by
    funext y
    by_cases h : x = y
    · subst y
      simp [coordinate]
    · simp [coordinate, h]
  simp [act, he, mul_assoc]

theorem act_one (p : (x : α) × G x) (h : p.2 = 1) (t : Colour G) : act p t = t := by
  have he : coordinate p = 1 := by
    funext x
    by_cases hx : p.1 = x
    · subst x
      simp [coordinate, h]
    · simp [coordinate, hx]
  simp [act, he]

theorem coordinate_inj {p q : (x : α) × G x} (hx : p.1 = q.1)
    (h : coordinate p = coordinate q) : p = q := by
  obtain ⟨x, g⟩ := p
  obtain ⟨y, k⟩ := q
  change x = y at hx
  subst y
  have he := congrFun h x
  simp [coordinate] at he
  rw [he]

abbrev Colours (G : α → Type*) := ℕ → Colour G

def siteValues {n : ℕ} (u : Fin n → Colours G) (x : Colours G) :
    Option (Fin n) → Colours G
  | none => x
  | some i => u i

def Incidence (Δ : Diagram P G a b) (u v : Fin Δ.cells → Colours G) (x y : Colours G) : Prop :=
  ∀ s, siteValues u x s.val.1 s.val.2 =
    act (Δ.label s) (siteValues v y (Δ.edge s).val.1 (Δ.edge s).val.2)

theorem exists_incidence (Δ : Diagram P G a b) (v : Fin Δ.cells → Colours G) (y : Colours G) :
    ∃ u x, Δ.Incidence u v x y := by
  let z : Option (Fin Δ.cells) → Colours G := fun o i =>
    if h : i < (P.sourceWord a Δ.rule o).length then
      let s : Site (P.sourceWord a Δ.rule) := ⟨(o, i), h⟩
      act (Δ.label s) (siteValues v y (Δ.edge s).val.1 (Δ.edge s).val.2)
    else ((none, 0), 1)
  refine ⟨fun i => z (some i), z none, ?_⟩
  rintro ⟨⟨_ | i, j⟩, hj⟩ <;> simp [siteValues, z, hj]

def genericValues {n : ℕ} (o : Option (Fin n)) (j : ℕ) : Colour G :=
  ((o.map Fin.val, j), 1)

theorem genericValues_inj {n : ℕ} {o o' : Option (Fin n)} {j j' : ℕ}
    {p q : (x : α) × G x} (hx : p.1 = q.1)
    (h : act p (genericValues o j) = act q (genericValues o' j')) :
    (o, j) = (o', j') ∧ p = q := by
  simp only [act, genericValues, mul_one, Prod.mk.injEq] at h
  refine ⟨Prod.ext ?_ h.1.2, coordinate_inj hx h.2⟩
  have hh := h.1.1
  cases o <;> cases o' <;> simp_all
  exact Fin.ext hh

theorem isomorphic_of_incidence {Δ Γ : Diagram P G a b} (e : Fin Δ.cells ≃ Fin Γ.cells)
    (he : ∀ i, Γ.rule (e i) = Δ.rule i)
    (hw : ∀ u v x y, Γ.Incidence u v x y → Δ.Incidence (u ∘ e) (v ∘ e) x y) :
    Δ.Isomorphic Γ := by
  refine ⟨e, he, ?_⟩
  intro s t ht
  let v : Fin Γ.cells → Colours G := fun i => genericValues (some i)
  let y : Colours G := genericValues (n := Γ.cells) none
  obtain ⟨u, x, h⟩ := Γ.exists_incidence v y
  have h₁ := h t
  have h₂ := hw _ _ _ _ h s
  rw [ht] at h₁
  have hmap (w : Fin Γ.cells → Colours G) (z : Colours G) (o : Option (Fin Δ.cells)) :
      siteValues (w ∘ e) z o = siteValues w z (o.map e) := by cases o <;> rfl
  have hv (o : Option (Fin Γ.cells)) : siteValues v y o = genericValues o := by cases o <;> rfl
  rw [hmap, hmap, hv] at h₂
  rw [hv] at h₁
  have hx : (Γ.label t).1 = (Δ.label s).1 := by
    rw [Γ.letter_label, Δ.letter_label]
    have hm : t = Site.map (F := P.sourceWord a Γ.rule) e
        (by rintro (_ | i); · rfl
            simp [Presentation.sourceWord, he]) s := Subtype.ext ht
    rw [hm, Site.letter_map]
  exact genericValues_inj hx (h₁.symm.trans h₂)

end Diagram

end

end B0190.Statements

module

public import B0190.Pictures.Relations

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

variable {g : Geometry}

def Reversible (g : Geometry) (Δ : Diagram P G a b) : Prop :=
  ∃ Γ : Diagram P G b a, Γ.Readable g ∧ (Δ.comp Γ).Reduces (identity P G a)

theorem Reversible.of_equivalent {Δ Γ : Diagram P G a b} (h : Γ.Reversible g)
    (he : Δ.Equivalent Γ) : Δ.Reversible g := by
  obtain ⟨Θ, hΘ, hr⟩ := h
  exact ⟨Θ, hΘ, .trans (.iso (he.comp (.refl _))) hr⟩

theorem Reversible.comp {Δ : Diagram P G a b} {Γ : Diagram P G b c} {Θ : Diagram P G a c}
    (h : Δ.Reversible g) (k : Γ.Reversible g) (hw : Δ.IsComposite Γ Θ) :
    Θ.Reversible g := by
  apply Reversible.of_equivalent _ hw.equivalent.symm
  obtain ⟨L, hl, hr⟩ := h
  obtain ⟨K, hk, hs⟩ := k
  exact ⟨_, hk.comp hl, (reduces_four hs).trans hr⟩

theorem reversible_elementary (P : Presentation α) (G : α → Type*) [∀ x, Group (G x)]
    (x y : List α) (r : P.Name × Bool) : (elementary x y P G r).Reversible g := by
  obtain ⟨Γ, hΓ, hl, _⟩ := exists_inverse_elementary (g := g) P G x y r
  exact ⟨Γ, hΓ, hl⟩

theorem IsElementary.reversible {Δ : Diagram P G a b} (h : Δ.IsElementary) :
    Δ.Reversible g := by
  obtain ⟨m, rule, w, l, hw, hl, hd⟩ := Δ
  obtain ⟨x, y, r, rfl, rfl, hm, hr, h₁, h₂⟩ := h
  change m = 1 at hm
  subst m
  have he : rule = fun _ => r := funext hr
  subst rule
  let Θ := elementary x y P G r
  apply Reversible.of_equivalent (reversible_elementary P G x y r)
  apply Isomorphic.equivalent
  refine ⟨Equiv.refl (Fin 1), fun _ => rfl, ?_⟩
  intro s t ht
  change t.val = (s.val.1.map id, s.val.2) at ht
  have he : t = s := Subtype.ext (by simpa using ht)
  subst t
  constructor
  · change (Θ.edge s).val = ((w s).val.1.map id, (w s).val.2)
    rw [Option.map_id]
    change (Θ.edge s).val = (w s).val
    obtain ⟨h₃, h₄, h₅, h₆⟩ := h₂ s
    obtain ⟨⟨_ | c, i⟩, hi⟩ := s
    · change (elementaryEdge x (P.input r) (P.output r) y ⟨(none, i), hi⟩).val = _
      by_cases h : i < x.length
      · simpa [elementaryEdge, h] using (h₃ rfl h).symm
      by_cases k : i < x.length + (P.input r).length
      · obtain ⟨ht, ht'⟩ := h₄ rfl (le_of_not_gt h) k
        simp [elementaryEdge, h, k]
        apply Prod.ext
        · change some (0 : Fin 1) = _
          have hfinite (o : Option (Fin 1)) (h : o.isSome) : some 0 = o := by
            cases o with
            | none => contradiction
            | some j => exact congrArg some (Subsingleton.elim _ _)
          exact hfinite _ ht
        · exact ht'.symm
      · simpa [elementaryEdge, h, k] using (h₅ rfl (le_of_not_gt k)).symm
    · exact (h₆ rfl).symm
  · have hh : (l s).1 = s.letter := hl s
    have hk : (l s).2 = 1 := h₁ s
    change (⟨s.letter, 1⟩ : (z : α) × G z) = l s
    rw [← hh, ← hk]

end Diagram

end

end B0190.Statements

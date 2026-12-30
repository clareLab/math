module

public import B0190.Pictures.Inverse

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

theorem Isomorphic.equivalent {Δ Γ : Diagram P G a b} (h : Δ.Isomorphic Γ) :
    Δ.Equivalent Γ := by
  obtain ⟨e, he, hw⟩ := h
  refine ⟨e, he, ?_⟩
  intro u v x y
  have hp (s : Site (P.sourceWord a Δ.rule)) (t : Site (P.sourceWord a Γ.rule))
      (ht : t.val = (s.val.1.map e, s.val.2)) :
      (siteValues u x t.val.1 t.val.2 =
        act (Γ.label t) (siteValues v y (Γ.edge t).val.1 (Γ.edge t).val.2)) ↔
      (siteValues (u ∘ e) x s.val.1 s.val.2 =
        act (Δ.label s) (siteValues (v ∘ e) y (Δ.edge s).val.1 (Δ.edge s).val.2)) := by
    obtain ⟨hq, hl⟩ := hw _ _ ht
    rw [ht, hq, hl]
    cases s.val.1 <;> cases (Δ.edge s).val.1 <;> rfl
  constructor
  · intro h s
    let t := Site.map (F := P.sourceWord a Γ.rule) e
      (by rintro (_ | i); · rfl
          simp [Presentation.sourceWord, he]) s
    exact (hp s t rfl).mp (h t)
  · intro h t
    let s := Site.map (F := P.sourceWord a Δ.rule) e.symm
      (by rintro (_ | i); · rfl
          simp [Presentation.sourceWord, ← he]) t
    apply (hp s t ?_).mpr (h s)
    change t.val = ((t.val.1.map e.symm).map e, t.val.2)
    obtain ⟨⟨_ | i, k⟩, hk⟩ := t <;> simp

theorem IsDipoleDeletion.contracts {Δ Γ : Diagram P G a b} (h : Δ.IsDipoleDeletion Γ) :
    Δ.Contracts Γ := by
  obtain ⟨i, j, e, hr, hw, hi, hc, he, hd⟩ := h
  refine ⟨i, j, e, hr, hi, hc, he, ?_⟩
  intro u v x y hu
  constructor
  · intro k hk
    let s : Site (P.sourceWord a Δ.rule) := ⟨(some i, k), hk⟩
    obtain ⟨hs, hl⟩ := hw s rfl
    have hh := hu s
    rw [hs, act_one _ hl] at hh
    exact hh
  intro hj t
  let s := Site.map (F := P.sourceWord a Δ.rule) e
    (by rintro (_ | c); · rfl
        simp [Presentation.sourceWord, he]) t
  have hmap (z : Fin Δ.cells → Colours G) (w : Colours G) (o : Option (Fin Γ.cells)) :
      siteValues (z ∘ e) w o = siteValues z w (o.map e) := by cases o <;> rfl
  rw [hmap, hmap]
  refine (hu s).trans ?_
  obtain ⟨h₁, h₂⟩ := hd t s rfl
  by_cases h : (Δ.edge s).val.1 = some i
  · have hk := (Δ.edge s).property
    rw [h] at hk
    change (Δ.edge s).val.2 < (P.input (Δ.rule i)).length at hk
    have hl : P.output (Δ.rule j) = P.input (Δ.rule i) := by
      rw [hr]
      cases Δ.rule i with
      | mk r d => cases d <;> rfl
    let p : Site (P.sourceWord a Δ.rule) :=
      ⟨(some j, (Δ.edge s).val.2), by change _ < (P.output (Δ.rule j)).length; rwa [hl]⟩
    obtain ⟨hp, z, l, k, hs, hq, ht⟩ := h₂ h p rfl
    rw [h, hs, ht, act_mul]
    apply congrArg (act (G := G) ⟨z, l⟩)
    have hh := hu p
    rw [hp, hq] at hh
    exact (hj _ hk).symm.trans hh
  · obtain ⟨hw', hl⟩ := h₁ h
    rw [hw', hl]

theorem IsComposite.equivalent {Δ : Diagram P G a b} {Γ : Diagram P G b c}
    {Θ : Diagram P G a c} (h : Δ.IsComposite Γ Θ) : (Δ.comp Γ).Equivalent Θ :=
  equivalent_composites (isComposite_comp _ _) h (.refl _) (.refl _)

end Diagram

end

end B0190.Statements

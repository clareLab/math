module

public import B0190.Pictures.Incidence

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)]
  {a b c d : List α}

def Contracts (Δ Γ : Diagram P G a b) : Prop :=
  ∃ (i j : Fin Δ.cells) (e : Fin Γ.cells → Fin Δ.cells),
    Δ.rule j = ((Δ.rule i).1, !(Δ.rule i).2) ∧
    Function.Injective e ∧ (∀ c, (c ≠ i ∧ c ≠ j) ↔ c ∈ Set.range e) ∧
    (∀ c, Δ.rule (e c) = Γ.rule c) ∧
    ∀ u v x y, Δ.Incidence u v x y →
      (∀ k < (P.output (Δ.rule i)).length, u i k = v j k) ∧
      ((∀ k < (P.input (Δ.rule i)).length, u j k = v i k) →
        Γ.Incidence (u ∘ e) (v ∘ e) x y)

theorem edge_of_values {Δ : Diagram P G a b} {i j : Fin Δ.cells}
    (h : ∀ u v x y, Δ.Incidence u v x y →
      ∀ k < (P.output (Δ.rule i)).length, u i k = v j k)
    (s : Site (P.sourceWord a Δ.rule)) (hs : s.val.1 = some i) :
    (Δ.edge s).val = (some j, s.val.2) ∧ (Δ.label s).2 = 1 := by
  let v : Fin Δ.cells → Colours G := fun c => genericValues (some c)
  let y : Colours G := genericValues (n := Δ.cells) none
  have hv (o : Option (Fin Δ.cells)) : siteValues v y o = genericValues o := by cases o <;> rfl
  obtain ⟨u, x, hu⟩ := Δ.exists_incidence v y
  have hk := s.property
  rw [hs] at hk
  have hw := hu s
  rw [hs, hv] at hw
  let p : (x : α) × G x := ⟨(Δ.label s).1, 1⟩
  have he : act (Δ.label s) (genericValues (Δ.edge s).val.1 (Δ.edge s).val.2) =
      act p (genericValues (some j) s.val.2) := by
    rw [act_one p rfl, ← hw]
    exact h _ _ _ _ hu _ hk
  obtain ⟨h₁, h₂⟩ := genericValues_inj (by rfl) he
  refine ⟨h₁, ?_⟩
  rw [h₂]

theorem genericValues_mul {n : ℕ} {o o' : Option (Fin n)} {k k' : ℕ}
    {p q r : (x : α) × G x} (hp : p.1 = q.1) (hr : p.1 = r.1)
    (h : act p (act q (genericValues o k)) = act r (genericValues o' k')) :
    (o, k) = (o', k') ∧
    ∃ (z : α) (g h : G z), p = ⟨z, g⟩ ∧ q = ⟨z, h⟩ ∧ r = ⟨z, g * h⟩ := by
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  obtain ⟨z, l⟩ := r
  change x = y at hp
  change x = z at hr
  subst y z
  rw [← act_mul] at h
  obtain ⟨h₁, h₂⟩ := genericValues_inj (by rfl) h
  exact ⟨h₁, x, i, j, rfl, rfl, h₂.symm⟩

theorem Contracts.deletion {Δ Γ : Diagram P G a b} (h : Δ.Contracts Γ)
    (hn : ∀ r, P.lhs r ≠ [] ∧ P.rhs r ≠ []) : Δ.IsDipoleDeletion Γ := by
  obtain ⟨i, j, e, hr, hinj, hrange, he, hw⟩ := h
  have hd := edge_of_values (i := i) (j := j) (Δ := Δ)
    (fun u v x y hu => (hw u v x y hu).1)
  refine ⟨i, j, e, hr, hd, hinj, hrange, he, ?_⟩
  have ho : P.output (Δ.rule i) ≠ [] := by
    cases Δ.rule i with
    | mk r d => cases d; exact (hn r).1; exact (hn r).2
  have hi : P.output (Δ.rule j) = P.input (Δ.rule i) := by
    rw [hr]
    cases Δ.rule i with
    | mk r d => cases d <;> rfl
  have hj (t : Site (P.sourceWord a Δ.rule)) (ht : t.val.1 = some j) :
      (Δ.edge t).val.1 ≠ some i := by
    obtain ⟨f, hf⟩ := Δ.acyclic
    let s : Site (P.sourceWord a Δ.rule) := ⟨(some i, 0), List.length_pos_iff.mpr ho⟩
    have hij := hf s i j rfl (by rw [(hd s rfl).1])
    exact fun h => (Nat.lt_asymm hij (hf t j i ht h))
  let v : Fin Δ.cells → Colours G := fun c => genericValues (some c)
  let y : Colours G := genericValues (n := Δ.cells) none
  obtain ⟨u, x, hu⟩ := Δ.exists_incidence v y
  let v' := Function.update v i (u j)
  obtain ⟨u', x', hu'⟩ := Δ.exists_incidence v' y
  have hv (o : Option (Fin Δ.cells)) (h : o ≠ some i) :
      siteValues v' y o = genericValues o := by
    cases o with
    | none => rfl
    | some c =>
      have hc : c ≠ i := fun h' => h (congrArg some h')
      exact Function.update_of_ne hc _ _
  have hv' (o : Option (Fin Γ.cells)) :
      siteValues (v' ∘ e) y o = genericValues (o.map e) := by
    cases o with
    | none => rfl
    | some c =>
      exact hv (some (e c)) (fun h => ((hrange _).mpr ⟨c, rfl⟩).1 (Option.some.inj h))
  have hz : Γ.Incidence (u' ∘ e) (v' ∘ e) x' y := by
    apply (hw _ _ _ _ hu').2
    intro k hk
    let t : Site (P.sourceWord a Δ.rule) :=
      ⟨(some j, k), by change k < (P.output (Δ.rule j)).length; rwa [hi]⟩
    have h₁ := hu' t
    have h₂ := hu t
    have hgen (o : Option (Fin Δ.cells)) : siteValues v y o = genericValues o := by
      cases o <;> rfl
    rw [hv _ (hj t rfl)] at h₁
    rw [hgen] at h₂
    change u' j k = Function.update v i (u j) i k
    rw [Function.update_self]
    exact h₁.trans h₂.symm
  intro t s hs
  have hp : (Δ.label s).1 = (Γ.label t).1 := by
    have hm : s = Site.map (F := P.sourceWord a Δ.rule) e
        (by rintro (_ | c); · rfl
            simp [Presentation.sourceWord, he]) t := Subtype.ext hs
    rw [Δ.letter_label, Γ.letter_label, hm, Site.letter_map]
  have hmap (o : Option (Fin Γ.cells)) :
      siteValues (u' ∘ e) x' o = siteValues u' x' (o.map e) := by cases o <;> rfl
  have h₁ := hu' s
  have h₂ := hz t
  rw [hs] at h₁
  rw [hmap, hv'] at h₂
  have h₃ := h₁.symm.trans h₂
  constructor
  · intro h
    rw [hv _ h] at h₃
    obtain ⟨hw', hl⟩ := genericValues_inj hp h₃
    exact ⟨hw', hl.symm⟩
  · intro h p hpt
    rw [h] at h₃
    have h₅ := hu p
    have hgen (o : Option (Fin Δ.cells)) : siteValues v y o = genericValues o := by
      cases o <;> rfl
    rw [hpt, hgen] at h₅
    have h₆ : siteValues v' y (some i) (Δ.edge s).val.2 =
        act (Δ.label p) (genericValues (Δ.edge p).val.1 (Δ.edge p).val.2) := by
      change Function.update v i (u j) i _ = _
      rw [Function.update_self]
      exact h₅
    rw [h₆] at h₃
    have hq : (Δ.label s).1 = (Δ.label p).1 := by
      rw [Δ.letter_label, Δ.letter_label, ← Δ.letter_edge s]
      simp only [Site.letter, hpt, h, Presentation.sourceWord, Presentation.targetWord, hi]
    exact genericValues_mul hq hp h₃

end Diagram

end

end B0190.Statements

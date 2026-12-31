module

public import B0196.Pictures.Congruence
public import B0190.Pictures.Cancellation

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

noncomputable section

variable {α : Type*} {P : Presentation α} {G : α → Type*} {a b c a' b' c' : List α}

theorem sourceWord_congr {n : ℕ} (rule : Fin n → P.Name × Bool) (h : a = a') :
    P.sourceWord a rule = P.sourceWord a' rule := by
  subst h
  rfl

theorem targetWord_congr {n : ℕ} (rule : Fin n → P.Name × Bool) (h : b = b') :
    P.targetWord b rule = P.targetWord b' rule := by
  subst h
  rfl

def recast (Δ : Diagram P G a b) (h : a = a') (h' : b = b') : Diagram P G a' b' where
  cells := Δ.cells
  rule := Δ.rule
  edge := (siteCongr (sourceWord_congr Δ.rule h)).symm.trans
    (Δ.edge.trans (siteCongr (targetWord_congr Δ.rule h')))
  label s := Δ.label ((siteCongr (sourceWord_congr Δ.rule h)).symm s)
  letter_edge s := by
    subst h h'
    exact Δ.letter_edge _
  letter_label s := by
    subst h h'
    exact Δ.letter_label _
  acyclic := by
    obtain ⟨f, hf⟩ := Δ.acyclic
    exact ⟨f, fun s i j hi hj => hf ((siteCongr (sourceWord_congr Δ.rule h)).symm s) i j hi hj⟩

theorem recast_rfl (Δ : Diagram P G a b) : recast Δ rfl rfl = Δ := rfl

theorem recast_cells (Δ : Diagram P G a b) (h : a = a') (h' : b = b') :
    (recast Δ h h').cells = Δ.cells := rfl

variable [∀ x, Group (G x)]

theorem incidence_recast (Δ : Diagram P G a b) (h : a = a') (h' : b = b')
    (u v : Fin Δ.cells → Colours G) (x y : Colours G) :
    (recast Δ h h').Incidence u v x y ↔ Δ.Incidence u v x y := by
  subst h h'
  rfl

theorem Equivalent.recast {Δ Γ : Diagram P G a b} (hΔ : Δ.Equivalent Γ) (h : a = a')
    (h' : b = b') : (recast Δ h h').Equivalent (recast Γ h h') := by
  subst h h'
  exact hΔ

theorem Reduces.recast {Δ Γ : Diagram P G a b} (hΔ : Δ.Reduces Γ) (h : a = a')
    (h' : b = b') : (recast Δ h h').Reduces (recast Γ h h') := by
  subst h h'
  exact hΔ

theorem Readable.recast {g : Geometry} {Δ : Diagram P G a b} (hΔ : Δ.Readable g) (h : a = a')
    (h' : b = b') : (recast Δ h h').Readable g := by
  subst h h'
  exact hΔ

theorem recast_comp (Δ : Diagram P G a b) (Γ : Diagram P G b c) (h : a = a') (h' : b = b')
    (h'' : c = c') :
    (recast Δ h h').comp (recast Γ h' h'') = recast (Δ.comp Γ) h h'' := by
  subst h h' h''
  rfl

omit [∀ x, Group (G x)] in
theorem recast_recast (Δ : Diagram P G a b) (h : a = a') (h' : b = b') {a'' b'' : List α}
    (k : a' = a'') (k' : b' = b'') :
    recast (recast Δ h h') k k' = recast Δ (h.trans k) (h'.trans k') := by
  subst h h' k k'
  rfl

theorem incidence_elementary_iff (p s : List α) (r : P.Name × Bool)
    (u v : Fin 1 → Colours G) (X Y : Colours G) :
    (elementary p s P G r).Incidence u v X Y ↔
      (∀ i < p.length, X i = Y i) ∧
      (∀ i < (P.input r).length, X (p.length + i) = v 0 i) ∧
      (∀ i < (P.output r).length, u 0 i = Y (p.length + i)) ∧
      (∀ i < s.length, X (p.length + (P.input r).length + i) =
        Y (p.length + (P.output r).length + i)) := by
  refine ⟨incidence_elementary P G p s r, ?_⟩
  rintro ⟨h1, h2, h3, h4⟩ t
  refine Eq.trans ?_ (act_one ((elementary p s P G r).label t) rfl _).symm
  obtain ⟨⟨_ | c, i⟩, hi⟩ := t
  · change i < (p ++ P.input r ++ s).length at hi
    simp only [List.length_append] at hi
    change X i = siteValues v Y
      (elementaryEdge p (P.input r) (P.output r) s ⟨(none, i), by
        simpa only [siteWord, List.length_append] using hi⟩).val.1
      (elementaryEdge p (P.input r) (P.output r) s ⟨(none, i), by
        simpa only [siteWord, List.length_append] using hi⟩).val.2
    by_cases ha : i < p.length
    · simpa [elementaryEdge, ha, siteValues] using h1 i ha
    by_cases hb : i < p.length + (P.input r).length
    · have hc : (0 : Fin 1) = Fin.mk 0 Nat.one_pos := rfl
      have := h2 (i - p.length) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at this
      simpa [elementaryEdge, ha, hb, siteValues] using this
    · have := h4 (i - p.length - (P.input r).length) (by omega)
      rw [show p.length + (P.input r).length + (i - p.length - (P.input r).length) = i by omega,
        show p.length + (P.output r).length + (i - p.length - (P.input r).length) =
          i - (P.input r).length + (P.output r).length by omega] at this
      simpa [elementaryEdge, ha, hb, siteValues] using this
  · obtain ⟨c, hc⟩ := c
    have hc0 : c = 0 := by
      change c < 1 at hc
      omega
    subst hc0
    change i < (P.output r).length at hi
    exact h3 i hi

end

end B0196

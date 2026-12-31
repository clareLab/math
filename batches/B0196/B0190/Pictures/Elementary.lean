module

public import B0190.Pictures.Sites

@[expose] public section

namespace B0190.Statements

noncomputable section

namespace Diagram

variable {α : Type*} (x u v y : List α)

def siteWord : Option (Fin 1) → List α
  | none => x ++ u ++ y
  | some _ => v

def elementaryEdge : Site (siteWord x u v y) → Site (siteWord x v u y)
  | ⟨(none, i), hi⟩ =>
    if h : i < x.length then
      ⟨(none, i), by simp [siteWord]; omega⟩
    else if k : i < x.length + u.length then
      ⟨(some 0, i - x.length), by simp [siteWord]; omega⟩
    else
      ⟨(none, i - u.length + v.length), by simp [siteWord] at hi ⊢; omega⟩
  | ⟨(some _, i), hi⟩ => ⟨(none, x.length + i), by simp [siteWord] at hi ⊢; omega⟩

theorem elementaryEdge_inverse :
    Function.LeftInverse (elementaryEdge x v u y) (elementaryEdge x u v y) := by
  rintro ⟨⟨_ | c, i⟩, hi⟩
  · apply Subtype.ext
    by_cases h : i < x.length
    · simp [elementaryEdge, h]
    by_cases k : i < x.length + u.length
    · simp [elementaryEdge, h, k, Nat.add_sub_of_le (le_of_not_gt h)]
    have hl : ¬ i - u.length + v.length < x.length := by omega
    have hm : ¬ i - u.length + v.length < x.length + v.length := by omega
    simp [elementaryEdge, h, k, hl, hm, Nat.sub_add_cancel (show u.length ≤ i by omega)]
  · have hc : c = 0 := Subsingleton.elim _ _
    subst c
    change i < v.length at hi
    simp [elementaryEdge, hi, Nat.not_lt_of_le (Nat.le_add_right x.length i)]

theorem elementaryEdge_letter (s : Site (siteWord x u v y)) :
    (elementaryEdge x u v y s).letter = s.letter := by
  obtain ⟨⟨_ | c, i⟩, hi⟩ := s
  · by_cases h : i < x.length
    · simp [Site.letter, elementaryEdge, h, siteWord, List.append_assoc,
        List.getElem_append_left]
    by_cases k : i < x.length + u.length
    · have h' : i < (x ++ u).length := by simpa
      simp [elementaryEdge, h, k]
      simp only [Site.letter, siteWord]
      rw [List.getElem_append_left h', List.getElem_append_right (le_of_not_gt h)]
    have hl : (x ++ v).length ≤ i - u.length + v.length := by simp; omega
    have hm : (x ++ u).length ≤ i := by simp; omega
    simp [elementaryEdge, h, k]
    simp only [Site.letter, siteWord]
    rw [List.getElem_append_right hl, List.getElem_append_right hm]
    congr 1
    simp
    omega
  · change i < v.length at hi
    have h' : x.length + i < (x ++ v).length := by simpa
    simp only [elementaryEdge, Site.letter, siteWord]
    rw [List.getElem_append_left h', List.getElem_append_right (Nat.le_add_right _ _)]
    simp

variable (P : Presentation α) (G : α → Type*) [∀ i, Group (G i)] (r : P.Name × Bool)

def siteCongr {n : ℕ} {f g : Option (Fin n) → List α} (h : f = g) : Site f ≃ Site g where
  toFun s := ⟨s.val, h ▸ s.property⟩
  invFun t := ⟨t.val, h.symm ▸ t.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem siteCongr_letter {n : ℕ} {f g : Option (Fin n) → List α} (h : f = g) (s : Site f) :
    (siteCongr h s).letter = s.letter := by
  subst g
  rfl

def elementaryEquiv :
    Site (P.sourceWord (x ++ P.input r ++ y) (n := 1) (fun _ => r)) ≃
      Site (P.targetWord (x ++ P.output r ++ y) (n := 1) (fun _ => r)) :=
  (siteCongr (g := siteWord x (P.input r) (P.output r) y)
    (by funext i; cases i <;> rfl)).trans
    ((Equiv.mk (elementaryEdge x (P.input r) (P.output r) y)
      (elementaryEdge x (P.output r) (P.input r) y)
      (elementaryEdge_inverse _ _ _ _) (elementaryEdge_inverse _ _ _ _)).trans
        (siteCongr (by funext i; cases i <;> rfl)))

def elementary : Diagram P G (x ++ P.input r ++ y) (x ++ P.output r ++ y) where
  cells := 1
  rule := fun _ => r
  edge := elementaryEquiv x y P r
  label s := ⟨s.letter, 1⟩
  letter_edge s := by
    simp only [elementaryEquiv, Equiv.trans_apply, siteCongr_letter, Equiv.coe_fn_mk,
      elementaryEdge_letter]
  letter_label _ := rfl
  acyclic := by
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨⟨_ | c, i⟩, hi⟩ j k hj hk
    · exact nomatch hj
    · change none = some k at hk
      contradiction

theorem isElementary_elementary : (elementary x y P G r).IsElementary := by
  refine ⟨x, y, r, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  rintro ⟨⟨_ | c, i⟩, hi⟩
  · let t := elementaryEdge x (P.input r) (P.output r) y ⟨(none, i), hi⟩
    change (none = (none : Option (Fin 1)) → i < x.length → t.val = (none, i)) ∧
      (none = (none : Option (Fin 1)) → x.length ≤ i → i < x.length + (P.input r).length →
        t.val.1.isSome ∧ t.val.2 = i - x.length) ∧
      (none = (none : Option (Fin 1)) → x.length + (P.input r).length ≤ i →
        t.val = (none, i - (P.input r).length + (P.output r).length)) ∧
      ((none : Option (Fin 1)).isSome → t.val = (none, x.length + i))
    simp only [t, elementaryEdge]
    split_ifs <;> simp <;> omega
  · refine ⟨?_, ?_, ?_, fun _ => rfl⟩ <;> intro h <;> exact nomatch h

end Diagram

end

end B0190.Statements

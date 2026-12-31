module

public import B0196.Pictures.Pieces

@[expose] public section

namespace B0196

open B0190.Statements B0190.Statements.Diagram

variable {α : Type*} {P : Presentation α} {G : α → Type*} [∀ x, Group (G x)] {a b : List α}

theorem coordinate_one (x : α) : coordinate (G := G) ⟨x, 1⟩ = 1 := by
  funext y
  by_cases hx : x = y
  · subst y
    simp [coordinate]
  · simp [coordinate, hx]

theorem incidence_straight (l : ∀ i, G (a.get i)) (u v : Fin (straight G P a l).cells → Colours G)
    (x y : Colours G) :
    (straight G P a l).Incidence u v x y ↔ ∀ i : Fin a.length, x i = act ⟨a.get i, l i⟩ (y i) := by
  constructor
  · intro h i
    exact h (Site.boundary _ i)
  · intro h
    rintro ⟨⟨_ | c, i⟩, hi⟩
    · exact h ⟨i, hi⟩
    · exact Fin.elim0 c

noncomputable def colourOf (l : ∀ i, G (a.get i)) (i : ℕ) : ∀ x, G x :=
  if h : i < a.length then coordinate ⟨a.get ⟨i, h⟩, l ⟨i, h⟩⟩ else 1

theorem act_eq_colourOf (l : ∀ i, G (a.get i)) (i : Fin a.length) (t : Colour G) :
    act ⟨a.get i, l i⟩ t = (t.1, colourOf l i * t.2) := by
  simp [act, colourOf, i.isLt]

theorem incidence_straight_iff (l : ∀ i, G (a.get i))
    (u v : Fin (straight G P a l).cells → Colours G) (x y : Colours G) :
    (straight G P a l).Incidence u v x y ↔
      ∀ i < a.length, x i = ((y i).1, colourOf l i * (y i).2) := by
  rw [incidence_straight]
  constructor
  · intro h i hi
    rw [h ⟨i, hi⟩, act_eq_colourOf]
  · intro h i
    rw [h i i.isLt, act_eq_colourOf]

theorem pair_one_mul (t : Colour G) (c : ∀ x, G x) (h : c = 1) : (t.1, c * t.2) = t := by
  rw [h, one_mul]

section Slide

variable (p s : List α) (r : P.Name × Bool)
  (l : ∀ i, G ((p ++ P.input r ++ s).get i)) (l' : ∀ i, G ((p ++ P.output r ++ s).get i))
  (h1 : ∀ i < p.length, colourOf l i = colourOf l' i)
  (h2 : ∀ i < (P.input r).length, colourOf l (p.length + i) = 1)
  (h3 : ∀ i < (P.output r).length, colourOf l' (p.length + i) = 1)
  (h4 : ∀ i < s.length, colourOf l (p.length + (P.input r).length + i) =
    colourOf l' (p.length + (P.output r).length + i))

include h1 h2 h3 h4 in
theorem straight_elementary_incidence (U V : Fin 1 → Colours G)
    (w₁ w₂ : Fin (straight G P _ l').cells → Colours G)
    (w₃ w₄ : Fin (straight G P _ l).cells → Colours G) (x z : Colours G) :
    (∃ y, (elementary p s P G r).Incidence U V x y ∧ (straight G P _ l').Incidence w₁ w₂ y z) ↔
      ∃ y, (straight G P _ l).Incidence w₃ w₄ x y ∧
        (elementary p s P G r).Incidence U V y z := by
  simp only [incidence_straight_iff, incidence_elementary_iff, List.length_append]
  constructor
  · rintro ⟨y, ⟨k1, k2, k3, k4⟩, ky⟩
    let y' : Colours G := fun j => if j < p.length then z j
      else if j < p.length + (P.input r).length then V 0 (j - p.length)
      else z (j - (P.input r).length + (P.output r).length)
    have y1 (i : ℕ) (hi : i < p.length) : y' i = z i := ite_eq_left hi
    have y2 (i : ℕ) (hi : i < (P.input r).length) : y' (p.length + i) = V 0 i := by
      simp only [y']
      rw [ite_eq_right (by omega : ¬ (p.length + i < p.length)),
        ite_eq_left (by omega : p.length + i < p.length + (P.input r).length),
        Nat.add_sub_cancel_left]
    have y3 (i : ℕ) : y' (p.length + (P.input r).length + i) =
        z (p.length + (P.output r).length + i) := by
      simp only [y']
      rw [ite_eq_right (by omega : ¬ (p.length + (P.input r).length + i < p.length)),
        ite_eq_right (by omega : ¬ (p.length + (P.input r).length + i <
          p.length + (P.input r).length))]
      congr 1
      omega
    refine ⟨y', ?_, y1, y2, fun i hi => ?_, fun i _ => y3 i⟩
    · intro i hi
      by_cases ha : i < p.length
      · rw [k1 i ha, ky i (by omega), y1 i ha, h1 i ha]
      by_cases hb : i < p.length + (P.input r).length
      · obtain ⟨j, rfl⟩ : ∃ j, i = p.length + j := ⟨i - p.length, by omega⟩
        rw [k2 j (by omega), y2 j (by omega), pair_one_mul _ _ (h2 j (by omega))]
      · obtain ⟨j, rfl⟩ : ∃ j, i = p.length + (P.input r).length + j :=
          ⟨i - p.length - (P.input r).length, by omega⟩
        rw [k4 j (by omega), ky (p.length + (P.output r).length + j) (by omega), y3 j,
          h4 j (by omega)]
    · rw [k3 i hi, ky (p.length + i) (by omega), pair_one_mul _ _ (h3 i hi)]
  · rintro ⟨y', kS, e1, e2, e3, e4⟩
    refine ⟨fun j => ((z j).1, colourOf l' j * (z j).2), ⟨?_, ?_, ?_, ?_⟩, fun i _ => rfl⟩
    · intro i hi
      dsimp only
      rw [kS i (by omega), e1 i hi, h1 i hi]
    · intro i hi
      rw [kS (p.length + i) (by omega), pair_one_mul _ _ (h2 i hi), e2 i hi]
    · intro i hi
      dsimp only
      rw [e3 i hi, pair_one_mul _ _ (h3 i hi)]
    · intro i hi
      dsimp only
      rw [kS (p.length + (P.input r).length + i) (by omega), e4 i hi, h4 i hi]

include h1 h2 h3 h4 in
theorem straight_comp_elementary :
    ((straight G P _ l).comp (elementary p s P G r)).Equivalent
      ((elementary p s P G r).comp (straight G P _ l')) := by
  have hc : ((straight G P _ l).comp (elementary p s P G r)).cells =
      ((elementary p s P G r).comp (straight G P _ l')).cells := Nat.add_comm _ _
  have hn (j : Fin (elementary p s P G r).cells) :
      finCongr hc (Fin.natAdd (straight G P _ l).cells j) =
        Fin.castAdd (straight G P _ l').cells j :=
    Fin.ext (by
      simp only [Fin.val_castAdd]
      exact Nat.zero_add _)
  have key (w : Fin ((elementary p s P G r).comp (straight G P _ l')).cells → Colours G) :
      (fun i => (w ∘ finCongr hc) (Fin.natAdd (straight G P _ l).cells i)) =
      fun i => w (Fin.castAdd (straight G P _ l').cells i) := by
    funext i
    exact congrArg w (hn i)
  refine ⟨finCongr hc, ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j => rw [hn, comp_rule_castAdd, comp_rule_natAdd]
  intro u v x z
  rw [incidence_comp, incidence_comp, key u, key v]
  exact straight_elementary_incidence p s r l l' h1 h2 h3 h4 _ _ _ _ _ _ x z

end Slide

theorem incidence_recast_elementary (p s : List α) (r : P.Name × Bool)
    (ha : p ++ P.input r ++ s = a) (hb : p ++ P.output r ++ s = b)
    (u v : Fin (recast (elementary p s P G r) ha hb).cells → Colours G) (X Y : Colours G) :
    (recast (elementary p s P G r) ha hb).Incidence u v X Y ↔
      (∀ i < p.length, X i = Y i) ∧
      (∀ i < (P.input r).length, X (p.length + i) = v ⟨0, Nat.one_pos⟩ i) ∧
      (∀ i < (P.output r).length, u ⟨0, Nat.one_pos⟩ i = Y (p.length + i)) ∧
      (∀ i < s.length, X (p.length + (P.input r).length + i) =
        Y (p.length + (P.output r).length + i)) := by
  subst ha hb
  exact incidence_elementary_iff p s r u v X Y

theorem straight_comp_recast_elementary (p s : List α) (r : P.Name × Bool)
    (ha : p ++ P.input r ++ s = a) (hb : p ++ P.output r ++ s = b)
    (l : ∀ i, G (a.get i)) (l' : ∀ i, G (b.get i))
    (h1 : ∀ i < p.length, colourOf l i = colourOf l' i)
    (h2 : ∀ i < (P.input r).length, colourOf l (p.length + i) = 1)
    (h3 : ∀ i < (P.output r).length, colourOf l' (p.length + i) = 1)
    (h4 : ∀ i < s.length, colourOf l (p.length + (P.input r).length + i) =
      colourOf l' (p.length + (P.output r).length + i)) :
    ((straight G P a l).comp (recast (elementary p s P G r) ha hb)).Equivalent
      ((recast (elementary p s P G r) ha hb).comp (straight G P b l')) := by
  subst ha hb
  exact straight_comp_elementary p s r l l' h1 h2 h3 h4

end B0196

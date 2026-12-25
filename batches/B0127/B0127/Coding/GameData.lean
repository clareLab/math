module

public import B0127.Halting.GameSystem
public import MIPRE.Foundations.GameDescription
public import Mathlib.Computability.Primrec.List

@[expose] public section

namespace B0127

open HaltingGameValue Primrec

namespace GameData

variable (g : GameData)

def weightSum (x y : ℕ) : ℕ :=
  (g.w.map fun t => if t.1 = x ∧ t.2.1 = y then t.2.2 else 0).sum

theorem questionWeight_eq (x y : ℕ) : g.questionWeight x y = weightSum g x y := by
  unfold HaltingGameValue.GameData.questionWeight weightSum
  induction g.w with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t.1 = x ∧ t.2.1 = y
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih,
        List.map_cons, List.sum_cons, ite_eq_left h]
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons,
        ite_eq_right h, zero_add]

theorem sum_fin_eq_sum_range (m : ℕ) (f : ℕ → ℕ) :
    ∑ x : Fin m, f x.val = ((List.range m).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

def totalSum : ℕ :=
  ((List.range (g.nX + 1)).map fun x =>
    ((List.range (g.nX + 1)).map fun y => weightSum g x y).sum).sum

theorem totalWeight_eq : g.totalWeight = totalSum g := by
  unfold HaltingGameValue.GameData.totalWeight totalSum
  simp_rw [questionWeight_eq]
  trans ∑ x : Fin (g.nX + 1),
    (fun x => ((List.range (g.nX + 1)).map fun y => weightSum g x y).sum) x.val
  · exact Finset.sum_congr rfl fun x _ => sum_fin_eq_sum_range _ _
  · exact sum_fin_eq_sum_range (g.nX + 1)
      (fun x => ((List.range (g.nX + 1)).map fun y => weightSum g x y).sum)

def posB (x y : ℕ) : Bool :=
  if totalSum g = 0 then (decide (x = 0) && decide (y = 0)) else !decide (weightSum g x y = 0)

def forbB (x y a b : ℕ) : Bool :=
  (decide (x = y) && !decide (a = b)) || (posB g x y && !decide ((x, y, a, b) ∈ g.acc))

theorem pos_mu_iff (x y : Fin (g.nX + 1)) : 0 < g.syncGame.μ x y ↔ posB g x y = true := by
  rw [HaltingGameValue.GameData.syncGame_μ]
  show 0 < (if g.totalWeight = 0 then (if x = 0 ∧ y = 0 then (1 : ℝ) else 0)
    else (g.questionWeight x.val y.val : ℝ) / (g.totalWeight : ℝ)) ↔ _
  rw [posB, totalWeight_eq, questionWeight_eq]
  by_cases h : totalSum g = 0
  · simp only [h, ↓reduceIte]
    by_cases hxy : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hxy
      simp
    · simp only [hxy, ↓reduceIte, lt_self_iff_false, false_iff, Bool.and_eq_true,
        decide_eq_true_eq]
      rintro ⟨h1, h2⟩
      exact hxy ⟨Fin.ext h1, Fin.ext h2⟩
  · have hT : (0 : ℝ) < totalSum g := by exact_mod_cast Nat.pos_of_ne_zero h
    simp only [h, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [div_pos_iff_of_pos_right hT, Nat.cast_pos, Nat.pos_iff_ne_zero]

theorem isForbidden_iff (x y : Fin (g.nX + 1)) (a b : Fin (g.nA + 1)) :
    IsForbidden g.syncGame (x, y, a, b) ↔ forbB g x y a b = true := by
  unfold IsForbidden forbB
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq,
    Bool.not_eq_true', decide_eq_false_iff_not]
  rw [pos_mu_iff, HaltingGameValue.GameData.syncGame_D]
  show _ ↔ _ ∨ _ ∧ (x.val, y.val, a.val, b.val) ∉ g.acc
  have hD : g.toGame.D x y a b =
      if x = y ∧ a ≠ b then false else decide ((x.val, y.val, a.val, b.val) ∈ g.acc) := rfl
  rw [hD]
  by_cases h : x = y ∧ a ≠ b
  · obtain ⟨rfl, hab⟩ := h
    simp only [true_and]
    exact iff_of_true (Or.inl hab) (Or.inl fun he => hab (Fin.ext he))
  · rw [ite_eq_right h]
    have h' : ¬ (x.val = y.val ∧ ¬ a.val = b.val) := fun ⟨h1, h2⟩ =>
      h ⟨Fin.ext h1, fun he => h2 (congrArg Fin.val he)⟩
    simp only [h', false_or, decide_eq_false_iff_not]
    constructor
    · rintro (⟨rfl, hab⟩ | hr)
      · exact absurd ⟨rfl, hab⟩ h
      · exact hr
    · exact Or.inr

theorem primrec_nX : Primrec GameData.nX :=
  (fst.comp (Primrec.of_equiv (e := GameData.equivTuple))).of_eq fun _ => rfl

theorem primrec_nA : Primrec GameData.nA :=
  (fst.comp (snd.comp (Primrec.of_equiv (e := GameData.equivTuple)))).of_eq fun _ => rfl

theorem primrec_w : Primrec GameData.w :=
  (fst.comp (snd.comp (snd.comp (Primrec.of_equiv (e := GameData.equivTuple))))).of_eq
    fun _ => rfl

theorem primrec_acc : Primrec GameData.acc :=
  (snd.comp (snd.comp (snd.comp (Primrec.of_equiv (e := GameData.equivTuple))))).of_eq
    fun _ => rfl

theorem primrec_weightSum : Primrec fun p : GameData × ℕ × ℕ => weightSum p.1 p.2.1 p.2.2 := by
  have hp : PrimrecPred fun q : (GameData × ℕ × ℕ) × ℕ × ℕ × ℕ =>
      q.2.1 = q.1.2.1 ∧ q.2.2.1 = q.1.2.2 :=
    PrimrecPred.and
      (PrimrecRel.comp Primrec.eq (fst.comp snd) (fst.comp (snd.comp fst)))
      (PrimrecRel.comp Primrec.eq (fst.comp (snd.comp snd)) (snd.comp (snd.comp fst)))
  exact (list_sum (list_map (primrec_w.comp fst)
    (Primrec.ite hp (snd.comp (snd.comp snd)) (const 0)).to₂)).of_eq fun p => rfl

theorem primrec_totalSum : Primrec totalSum := by
  have hr : Primrec fun g : GameData => List.range (g.nX + 1) :=
    list_range.comp (succ.comp primrec_nX)
  refine (list_sum (list_map hr (list_sum (list_map (hr.comp fst)
    (primrec_weightSum.comp (Primrec.pair (fst.comp fst)
      (Primrec.pair (snd.comp fst) snd))).to₂)).to₂)).of_eq fun g => rfl

theorem primrec_forbB :
    Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ => forbB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hx : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ => p.2.1 := fst.comp snd
  have hy : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ => p.2.2.1 := fst.comp (snd.comp snd)
  have ha : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp snd))
  have hb : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp snd))
  have hdec : ∀ {f h : GameData × ℕ × ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec h →
      Primrec fun p => decide (f p = h p) := fun hf hh =>
    (PrimrecRel.comp Primrec.eq hf hh).decide
  have hpos : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ => posB p.1 p.2.1 p.2.2.1 :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq (primrec_totalSum.comp fst) (const 0))
      (Primrec.and.comp (hdec hx (const 0)) (hdec hy (const 0)))
      (Primrec.not.comp (hdec (primrec_weightSum.comp (Primrec.pair fst (Primrec.pair hx hy)))
        (const 0)))).of_eq fun p => rfl
  have hmem : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ =>
      decide ((p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) ∈ p.1.acc) := by
    have h1 : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ =>
        decide (p.1.acc.idxOf (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) < p.1.acc.length) :=
      (PrimrecRel.comp Primrec.nat_lt (list_idxOf.comp
        (Primrec.pair hx (Primrec.pair hy (Primrec.pair ha hb))) (primrec_acc.comp fst))
        (list_length.comp (primrec_acc.comp fst))).decide
    exact h1.of_eq fun p => by simp only [List.idxOf_lt_length_iff]
  exact (Primrec.or.comp (Primrec.and.comp (hdec hx hy) (Primrec.not.comp (hdec ha hb)))
    (Primrec.and.comp hpos (Primrec.not.comp hmem))).of_eq fun p => rfl

end GameData

end B0127

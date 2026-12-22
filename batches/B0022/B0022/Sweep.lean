module

public import B0022.Prefix
public import B0013.RegisterUpper

@[expose] public section

namespace B0022.Alternation
open B0013 B0013.Bits B0013.Wide.Uniform B0022.Statements
open B0012.Statements (ClauseSet Block Assignment Falsified Holds step put eval)
open B0013.Register (Seed stream read_poly)

def places (labels : List ℕ) : List Word := (List.range labels.length).map unary

def valueAt (vals j : Word) : Bool := (vals.drop j.length).headD false

def labelAt (labels : List ℕ) (j : Word) : ℕ := (labels.drop j.length).headD 0

def cell (r : ℕ) (labels : List ℕ) (vals : Word) (y x : Seed) (j : Word) : Bool :=
  if labelAt labels j = 2 * r then stream y j.length
  else if labelAt labels j = 2 * r + 1 then stream x j.length else valueAt vals j

def update (r : ℕ) (labels : List ℕ) (vals : Word) (y x : Seed) : Word :=
  (places labels).map (cell r labels vals y x)

def satisfied (p : LabelledInstance) (vals : Word) : Bool :=
  p.2.all fun c => c.any fun lit => (places p.1).any fun j =>
    decide (lit.1 = j.length) && decide (valueAt vals j = lit.2)

def sweep (p : LabelledInstance) (l : List Seed) : List ℕ → Word → Bool
  | [], vals => !satisfied p vals
  | r :: rs, vals => l.any fun y => l.all fun x => sweep p l rs (update r p.1 vals y x)

def values (vals : Word) : Assignment := fun i => vals.getD i false

theorem places_poly : Poly places :=
  (enumeration.comp (Poly.const (A := ℕ) false).map).congr (by simp [places])

theorem update_poly (r : ℕ) :
    Poly (fun q : ((List ℕ × Word) × Seed) × Seed => update r q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let Q := ((List ℕ × Word) × Seed) × Seed
  have labelP : Poly (fun q : Q × Word => labelAt q.1.1.1.1 q.2) :=
    (Poly.head 0).comp (Poly.drop.comp (Poly.snd.pair Poly.fst.first.first.first))
  have yP : Poly (fun q : Q × Word => stream q.1.1.2 q.2.length) :=
    read_poly.comp (Poly.fst.first.second.pair Poly.snd)
  have xP : Poly (fun q : Q × Word => stream q.1.2 q.2.length) :=
    read_poly.comp (Poly.fst.second.pair Poly.snd)
  have vP : Poly (fun q : Q × Word => valueAt q.1.1.1.2 q.2) :=
    (Poly.head false).comp (Poly.drop.comp (Poly.snd.pair Poly.fst.first.first.second))
  have cellP : Poly (fun q : Q × Word => cell r q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) :=
    ((labelP.eq (Poly.const (2 * r))).ite yP ((labelP.eq (Poly.const (2 * r + 1))).ite xP vP)).congr
      fun q => by simp [cell]
  exact ((Poly.map cellP).comp (duplicate.comp (Poly.ident.pair
    (places_poly.comp Poly.fst.first.first)))).congr fun q => by simp [update]

theorem satisfied_poly : Poly (fun q : LabelledInstance × Word => satisfied q.1 q.2) := by
  let E := List ℕ × Word
  have hit : Poly (fun q : (E × B0012.Statements.Literal) × Word =>
      decide (q.1.2.1 = q.2.length) && decide (valueAt q.1.1.2 q.2 = q.1.2.2)) :=
    (Poly.fst.second.first.eq (Poly.length.comp Poly.snd)).and
      (((Poly.head false).comp (Poly.drop.comp (Poly.snd.pair Poly.fst.first.second))).eq
        Poly.fst.second.second)
  have lit := hit.any.comp (Poly.ident.pair (places_poly.comp Poly.fst.first))
  exact (lit.any.all.comp ((Poly.fst.first.pair Poly.snd).pair Poly.fst.second)).congr
    fun _ => rfl

theorem sweep_poly (rs : List ℕ) :
    Poly (fun q : (LabelledInstance × List Seed) × Word => sweep q.1.1 q.1.2 rs q.2) := by
  induction rs with
  | nil => exact (satisfied_poly.comp (Poly.fst.first.pair Poly.snd)).neg
  | cons r rs ih =>
    let Q := (LabelledInstance × List Seed) × Word
    have inner : Poly (fun q : (Q × Seed) × Seed =>
        sweep q.1.1.1.1 q.1.1.1.2 rs (update r q.1.1.1.1.1 q.1.1.2 q.1.2 q.2)) :=
      ih.comp (Poly.fst.first.first.pair ((update_poly r).comp
        (((Poly.fst.first.first.first.first.pair Poly.fst.first.second).pair
          Poly.fst.second).pair Poly.snd)))
    have third := inner.all.comp (Poly.ident.pair
      (show Poly (fun q : Q × Seed => q.1.1.2) from Poly.fst.first.second))
    have first := third.any.comp (Poly.ident.pair
      (show Poly (fun q : Q => q.1.2) from Poly.fst.second))
    exact first.congr fun _ => rfl

theorem valueAt_unary (vals : Word) (i : ℕ) : valueAt vals (unary i) = vals.getD i false := by
  simp [valueAt, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

theorem labelAt_unary (labels : List ℕ) (i : ℕ) : labelAt labels (unary i) = labels.getD i 0 := by
  simp [labelAt, List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]

theorem update_length (r : ℕ) (labels : List ℕ) (vals : Word) (y x : Seed) :
    (update r labels vals y x).length = labels.length := by
  simp [update, places]

theorem update_eq {r : ℕ} {labels : List ℕ} {vals : Word} (h : vals.length = labels.length)
    (y x : Seed) :
    values (update r labels vals y x) =
      step (values vals) (labelBlock labels (2 * r), labelBlock labels (2 * r + 1))
        (stream y) (stream x) := by
  funext i
  by_cases hi : i < labels.length
  · have e : labels.getD i 0 = labels[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have get : (update r labels vals y x).getD i false = cell r labels vals y x (unary i) := by
      simp [update, places, List.getD_eq_getElem?_getD, hi]
    simp only [values, get, cell, labelAt_unary, e, length_unary, valueAt_unary, step, put,
      labelBlock, Finset.mem_filter, Finset.mem_range, hi, true_and, List.getElem?_eq_getElem hi,
      Option.some.injEq]
    split_ifs <;> first | rfl | omega
  have far : (update r labels vals y x).getD i false = false := by
    simp [List.getD_eq_getElem?_getD, update_length, show labels.length ≤ i by omega]
  have far' : vals.getD i false = false := by
    simp [List.getD_eq_getElem?_getD, show vals.length ≤ i by omega]
  have out : ∀ j, i ∉ labelBlock labels j := by simp [labelBlock, hi]
  simp only [values, step, put, out, ↓reduceIte]
  rw [far, far']

theorem satisfied_eq {p : LabelledInstance} (idx : ∀ c ∈ p.2, ∀ l ∈ c, l.1 < p.1.length)
    (vals : Word) :
    satisfied p vals = eval p.2 (values vals) := by
  apply Bool.eq_iff_iff.mpr
  simp only [satisfied, eval, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  apply exists_congr
  intro lit
  apply and_congr_right
  intro hl
  constructor
  · rintro ⟨j, hj, eq, val⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hj
    rw [length_unary] at eq
    subst eq
    rw [valueAt_unary] at val
    exact val
  intro val
  exact ⟨unary lit.1, List.mem_map.mpr ⟨_, List.mem_range.mpr (idx c hc lit hl), rfl⟩,
    (length_unary _).symm, by rw [valueAt_unary]; exact val⟩

theorem falsified_iff_eval (f : B0012.Statements.CNF) (a : Assignment) :
    Falsified f.toFinset a ↔ eval f a = false := by
  simp [Falsified, Holds, eval]

theorem sweep_iff {p : LabelledInstance} {l : List Seed}
    (idx : ∀ c ∈ p.2, ∀ l ∈ c, l.1 < p.1.length) :
    ∀ (rs : List ℕ) (vals : Word), vals.length = p.1.length →
      (sweep p l rs vals = true ↔ LoseOn l p.2.toFinset
        (rs.map fun r => (labelBlock p.1 (2 * r), labelBlock p.1 (2 * r + 1))) (values vals))
  | [], vals, _ => by simp [sweep, LoseOn, satisfied_eq idx, falsified_iff_eval]
  | r :: rs, vals, h => by
    simp only [sweep, List.any_eq_true, List.all_eq_true, List.map_cons, LoseOn]
    refine exists_congr fun y => and_congr_right fun _ => forall₂_congr fun x _ => ?_
    rw [sweep_iff idx rs _ (update_length ..), update_eq h]

theorem values_init (labels : List ℕ) :
    values (labels.map fun _ => false) = fun _ => false := by
  funext i
  simp [values, List.getD_eq_getElem?_getD]

end B0022.Alternation

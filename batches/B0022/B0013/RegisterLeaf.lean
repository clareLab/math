module

public import B0013.RegisterGame

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits Wide.Uniform

abbrev FourSeeds := ((Seed × Seed) × Seed) × Seed

def choose (c : Raw.QuantTag) (s : FourSeeds) : Seed :=
  if c.1 then (if c.2 then s.2 else s.1.2) else (if c.2 then s.1.1.2 else s.1.1.1)

def atBit (l : List Raw.QuantTag) (z : FourSeeds) (j : Word) : Bool :=
  let c := (l.drop j.length).headD (false, false)
  stream (choose c z) j.length

def positions (l : List Raw.QuantTag) := (List.range l.length).map unary

def leaf (p : Instance) (z : FourSeeds) :=
  p.2.all fun c => c.any fun lit => (positions p.1).any fun j =>
    (lit.1 == j.length) && (atBit p.1 z j == lit.2)

theorem atBit_ok {l : List Raw.QuantTag} {i : Nat} (hi : i < l.length)
    (y x u v : Seed) :
    atBit l (((y, x), u), v) (unary i) =
      step (step (fun _ => false) (Raw.headPair l) (stream y) (stream x))
        (Raw.tailPair l) (stream u) (stream v) i := by
  simp only [atBit, length_unary, List.headD_eq_head?_getD, List.head?_drop,
    List.getElem?_eq_getElem hi, Option.getD_some, step, put, Raw.headPair, Raw.tailPair,
    Raw.member]
  rcases l[i] with ⟨_|_, _|_⟩ <;> simp [choose]

theorem leaf_ok {p : Instance} {d : Nat} (valid : Raw.legal d p = true)
    (y x u v : Seed) :
    leaf p (((y, x), u), v) = true ↔
      eval p.2 (step (step (fun _ => false) (Raw.headPair p.1) (stream y) (stream x))
        (Raw.tailPair p.1) (stream u) (stream v)) = true := by
  have idx := (Raw.well_formed.mp valid).2
  simp only [leaf, eval, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  constructor
  · rintro ⟨l, hl, j, hj, eq, val⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    rw [length_unary] at eq
    subst i
    exact ⟨l, hl, (atBit_ok (idx c hc l hl) y x u v).symm.trans val⟩
  rintro ⟨l, hl, val⟩
  have lt := idx c hc l hl
  exact ⟨l, hl, unary l.1, List.mem_map.mpr ⟨_, List.mem_range.mpr lt, rfl⟩,
    (length_unary _).symm, (atBit_ok lt y x u v).trans val⟩

theorem positions_poly : Poly positions := by
  have reps : Poly (fun l : List Raw.QuantTag => l.map fun _ => false) :=
    (Poly.const (A := Raw.QuantTag) false).map
  exact (enumeration.comp reps).congr (by simp [positions])

theorem choose_poly : Poly (fun p : Raw.QuantTag × FourSeeds => choose p.1 p.2) :=
  Poly.fst.first.ite (Poly.fst.second.ite Poly.snd.second Poly.snd.first.second)
    (Poly.fst.second.ite Poly.snd.first.first.second Poly.snd.first.first.first)

theorem leaf_poly : Poly (fun p : Instance × FourSeeds => leaf p.1 p.2) := by
  let E := List Raw.QuantTag × FourSeeds
  let hit (q : (E × Literal) × Word) :=
    (q.1.2.1 == q.2.length) && (atBit q.1.1.1 q.1.1.2 q.2 == q.1.2.2)
  have col : Poly (fun q : (E × Literal) × Word =>
      (q.1.1.1.drop q.2.length).headD (false, false)) :=
    (Bits.Poly.head _).comp (Poly.drop.comp (Poly.snd.pair Poly.fst.first.first))
  have step : Poly hit := by
    have seed := choose_poly.comp (col.pair Poly.fst.first.second)
    have val := read_poly.comp (seed.pair Poly.snd)
    refine (((Poly.fst.second.first.eq (Poly.length.comp Poly.snd)).and
      (val.eq Poly.fst.second.second)) : Poly (fun q : (E × Literal) × Word =>
        decide (q.1.2.1 = q.2.length) &&
        decide (atBit q.1.1.1 q.1.1.2 q.2 = q.1.2.2))).congr ?_
    intro q
    apply Bool.eq_iff_iff.mpr
    simp [hit]
  have lit := step.any.comp (Poly.ident.pair (positions_poly.comp Poly.fst.first))
  exact lit.any.all.comp ((Poly.fst.first.pair Poly.snd).pair Poly.fst.second)

end B0013.Register

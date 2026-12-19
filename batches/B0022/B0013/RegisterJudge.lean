module

public import B0013.RegisterLeaf

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits Wide.Uniform

def challenge (p : Raw.Packet) (l : List Seed) : Bool :=
  l.any fun y => l.all fun x => l.any fun u => l.all fun v =>
    !(leaf p (((y, x), u), v))

theorem challenge_poly : Poly (fun q : Raw.Packet × List Seed => challenge q.1 q.2) := by
  let R := Raw.Packet × List Seed
  let A := R × Seed
  let B := A × Seed
  let C := B × Seed
  have final : Poly (fun q : C × Seed =>
      !(leaf q.1.1.1.1.1 (((q.1.1.1.2, q.1.1.2), q.1.2), q.2))) :=
    (leaf_poly.comp (Poly.fst.first.first.first.first.pair
      (((Poly.fst.first.first.second.pair Poly.fst.first.second).pair
        Poly.fst.second).pair Poly.snd))).neg
  have third := final.all.comp (Poly.ident.pair
    (show Poly (fun q : C => q.1.1.1.2) from Poly.ident.first.first.first.second))
  have second := third.any.comp (Poly.ident.pair
    (show Poly (fun q : B => q.1.1.2) from Poly.ident.first.first.second))
  have first := second.all.comp (Poly.ident.pair
    (show Poly (fun q : A => q.1.2) from Poly.ident.first.second))
  exact first.any.comp (Poly.ident.pair Poly.snd)

theorem legal_poly (d : Nat) : Poly (Raw.legal d) := by
  have existsIndex : Poly (fun t : List Raw.Colour × Literal =>
      (positions t.1).any fun j => decide (t.2.1 = j.length)) :=
    (show Poly (fun q : Literal × Word => decide (q.1.1 = q.2.length)) from
      Poly.fst.first.eq (Poly.length.comp Poly.snd)).any.comp
        (Poly.snd.pair (positions_poly.comp Poly.fst))
  have inRange : Poly (fun t : List Raw.Colour × Literal => decide (t.2.1 < t.1.length)) := by
    refine existsIndex.congr ?_
    intro t
    apply Bool.eq_iff_iff.mpr
    simp [positions]
  have short : Poly (fun q : List Raw.Colour × Clause => decide (q.2.length ≤ d)) := by
    have copies : Poly (fun c : Clause => c.map fun _ => false) := (Poly.const false).map
    refine (Poly.fits.comp ((copies.comp Poly.snd).pair (Poly.const (unary d)))).congr ?_
    intro q
    simp
  exact (short.and inRange.all).all

theorem challenge_iff {d : Nat} {p : Raw.Packet} (valid : Raw.legal d p = true) (s : Nat) :
    challenge p (pairs (level s)) = true ↔ Misses (family s) p := by
  classical
  simp only [challenge, List.any_eq_true, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    leaf_ok valid, Misses, family, Finset.exists_mem_image, Finset.forall_mem_image,
    List.mem_toFinset]

def judge (d : Nat) (p : Raw.Packet) (ws : List Word) :=
  Raw.legal d p && !(challenge p (pairs ws))

theorem judge_poly (d : Nat) : Poly (fun q : Raw.Packet × List Word => judge d q.1 q.2) :=
  ((legal_poly d).comp Poly.fst).and
    (challenge_poly.comp (Poly.fst.pair (pairs_poly.comp Poly.snd))).neg

theorem judge_iff {d : Nat} (wide : 3 ≤ d) (p : Raw.Packet) :
    judge d p (level (depth d p)) = true ↔ Raw.TrueAt d p := by
  unfold judge Raw.TrueAt
  rw [Bool.and_eq_true]
  apply and_congr_right
  intro valid
  rw [Bool.not_eq_true', ← Bool.not_eq_true, challenge_iff valid, complete wide valid, not_not]

end B0013.Register

module

public import B0013.RegisterCheck
public import B0013.RegisterExpansion

@[expose] public section

namespace B0013.Register
open Statements Finset

open B0013.Bits Polynomial Wide.Uniform

def check (d : Nat) (p : Instance) := gameCheck d p (level (depth d p))

def load (w : Word) : Bool × Instance := unpack ([], []) w

def solve (d : Nat) (w : Word) := (load w).1 && check d (load w).2

theorem solve_iff {d : Nat} (wide : 3 ≤ d) (w : Word) :
    solve d w = true ↔ Raw.Language d w := by
  simp only [solve, check, Raw.Language, ← decode_eq_some, load, unpack]
  cases h : (Bits.decode w : Option Instance) <;> simp [gameCheck_iff wide]

theorem check_runs (d : Nat) :
    ∃ t, ∃ P : Polynomial Nat, Runs (check d) t ∧
      ∀ p, t p ≤ P.eval (width p + 2^depth d p) := by
  obtain ⟨i, A, prepare, pa⟩ := depth_poly d
  obtain ⟨e, B, make, pb⟩ := expand
  obtain ⟨j, C, finish, pc⟩ := gameCheck_poly d
  have setup := (Runs.atom (Primitive.copy (A := Instance))).pair (prepare.comp make)
  have run := setup.comp finish
  simp only [length_unary, id_eq] at run
  let S := (1 + 4*X) + (A+B) + C.comp (X+B)
  refine ⟨_, S, run, fun p => ?_⟩
  let z := width p + 2^depth d p
  have l : width p ≤ z := Nat.le_add_right ..
  have r : 2^depth d p ≤ z := Nat.le_add_left ..
  have a := (pa p).trans (Bits.eval_mono A l)
  have b := pb (unary (depth d p))
  rw [length_unary] at b
  have work := b.trans (Bits.eval_mono B r)
  have endSize : width (p, level (depth d p)) ≤ (X+B).eval z := by
    rw [width_pair, eval_add, eval_X]
    exact Nat.add_le_add l ((Nat.le_add_left ..).trans work)
  have last := (pc _).trans (Bits.eval_mono C endSize)
  change 2*width p + (1+width p+width p) +
    (i p + e (unary (depth d p))) + j (p, level (depth d p)) ≤ S.eval z
  simp only [S, eval_add, eval_mul, eval_ofNat, eval_one, eval_X, eval_comp]
  rw [eval_add, eval_X] at last
  omega

theorem load_width (w : Word) : width (load w).2 ≤ w.length+2 := by
  unfold load unpack
  split
  · simp
  rename_i p h
  have e : width p = w.length := congrArg List.length (decode_eq_some.mp h)
  exact e.le.trans (Nat.le_add_right ..)

theorem run (d : Nat) :
    ∃ t, ∃ P : Polynomial Nat, Runs (solve d) t ∧
      ∀ w, t w ≤ P.eval (w.length + 2^depth d (load w).2) := by
  have parse : Poly load := Poly.parse _
  obtain ⟨a, A, ra, pa⟩ := parse.first.on_words
  obtain ⟨b, B, rb, pb⟩ := parse.second.on_words
  obtain ⟨c, C, rc, pc⟩ := check_runs d
  have out : Poly (fun q : Bool × Bool => q.1 && q.2) := Poly.fst.and Poly.snd
  obtain ⟨e, E, re, pe⟩ := out
  let S := 4*X+2+A+(B+C.comp (X+2))+Polynomial.C (E.eval 2)
  refine ⟨_, S, (ra.pair (rb.comp rc)).comp re, fun w => ?_⟩
  let z := w.length + 2^depth d (load w).2
  have len : w.length ≤ z := Nat.le_add_right ..
  have first := (pa w).trans (Bits.eval_mono A len)
  have second := (pb w).trans (Bits.eval_mono B len)
  have work := (pc (load w).2).trans (Bits.eval_mono C
    (show width (load w).2 + 2^depth d (load w).2 ≤ z+2 by
      have := load_width w; unfold z; omega))
  have last := pe ((load w).1, check d (load w).2)
  simp only [width_bit, width_pair, show (1:Nat)+1 = 2 from rfl] at last
  change 2*width w + a w + (b w + c (load w).2) + e ((load w).1, check d (load w).2) ≤ S.eval z
  simp only [S, width_word, eval_add, eval_mul, eval_ofNat, eval_X, eval_comp, eval_C]
  omega

end B0013.Register

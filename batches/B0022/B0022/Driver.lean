module

public import B0013.TapeClock
public import B0013.RegisterUpper
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0022
open B0013 B0013.Bits B0013.Wide.Uniform B0013.Statements Polynomial

def load {A : Type} [Binary A] (fallback : A) (w : Word) : Bool × A := unpack fallback w

def depth {A : Type} (σ N : A → ℕ) (p : A) : ℕ := σ p + width (N p)

def check {A : Type} (σ N : A → ℕ) (judge : A × List Word → Bool) (p : A) : Bool :=
  judge (p, Register.level (depth σ N p))

def solve {A : Type} [Binary A] (fallback : A) (σ N : A → ℕ)
    (judge : A × List Word → Bool) (w : Word) : Bool :=
  (load fallback w).1 && judge ((load fallback w).2, Register.level (depth σ N (load fallback w).2))

section
variable {A : Type} [Binary A]

theorem depth_poly {σ N : A → ℕ} (hσ : Small (id : A → A) σ) (hN : On (id : A → A) N) :
    Poly (fun p => unary (depth σ N p)) := by
  obtain ⟨g, pg, eq⟩ := hN
  have len : Poly (fun p : A => Bits.encode (g p)) := Poly.pack.comp pg
  have size : Small (id : A → A) (fun p => width (N p)) := by
    refine ⟨_, Poly.copies.comp (len.pair (Poly.const false)), fun p => ?_⟩
    have e := eq p
    simp only [id_eq] at e
    show List.replicate (Bits.encode (g p)).length false = unary (width (N p))
    rw [e]
    rfl
  obtain ⟨_, work, same⟩ := hσ.add size
  exact work.congr same

theorem check_runs {σ N : A → ℕ} (hσ : Small (id : A → A) σ) (hN : On (id : A → A) N)
    {judge : A × List Word → Bool} (hj : Poly judge) :
    ∃ t, ∃ P : Polynomial ℕ, Runs (check σ N judge) t ∧
      ∀ p, t p ≤ P.eval (width p + 2 ^ depth σ N p) := by
  obtain ⟨i, A', prepare, pa⟩ := depth_poly hσ hN
  obtain ⟨e, B, make, pb⟩ := Register.expand
  obtain ⟨j, C, finish, pc⟩ := hj
  have setup := (Runs.atom (Primitive.copy (A := A))).pair (prepare.comp make)
  have run := setup.comp finish
  simp only [length_unary, id_eq] at run
  let S := (1 + 4 * X) + (A' + B) + C.comp (X + B)
  refine ⟨_, S, run, fun p => ?_⟩
  let z := width p + 2 ^ depth σ N p
  have l : width p ≤ z := Nat.le_add_right ..
  have r : 2 ^ depth σ N p ≤ z := Nat.le_add_left ..
  have a := (pa p).trans (Bits.eval_mono A' l)
  have b := pb (unary (depth σ N p))
  rw [length_unary] at b
  have work := b.trans (Bits.eval_mono B r)
  have endSize : width (p, Register.level (depth σ N p)) ≤ (X + B).eval z := by
    rw [width_pair, eval_add, eval_X]
    exact Nat.add_le_add l ((Nat.le_add_left ..).trans work)
  have last := (pc _).trans (Bits.eval_mono C endSize)
  change 2 * width p + (1 + width p + width p) +
    (i p + e (unary (depth σ N p))) + j (p, Register.level (depth σ N p)) ≤ S.eval z
  simp only [S, eval_add, eval_mul, eval_ofNat, eval_one, eval_X, eval_comp]
  rw [eval_add, eval_X] at last
  omega

theorem load_width (fallback : A) (w : Word) :
    width (load fallback w).2 ≤ w.length + width fallback := by
  unfold load unpack
  split
  · exact Nat.le_add_left ..
  rename_i p h
  have e : width p = w.length := congrArg List.length (decode_eq_some.mp h)
  exact e.le.trans (Nat.le_add_right ..)

theorem run (fallback : A) {σ N : A → ℕ} (hσ : Small (id : A → A) σ) (hN : On (id : A → A) N)
    {judge : A × List Word → Bool} (hj : Poly judge) :
    ∃ t, ∃ P : Polynomial ℕ, Runs (solve fallback σ N judge) t ∧
      ∀ w, t w ≤ P.eval (w.length + 2 ^ depth σ N (load fallback w).2) := by
  have parse : Poly (load fallback) := Poly.parse _
  obtain ⟨a, A', ra, pa⟩ := parse.first.on_words
  obtain ⟨b, B, rb, pb⟩ := parse.second.on_words
  obtain ⟨c, C, rc, pc⟩ := check_runs hσ hN hj
  have out : Poly (fun q : Bool × Bool => q.1 && q.2) := Poly.fst.and Poly.snd
  obtain ⟨e, E, re, pe⟩ := out
  let S := 4 * X + 2 + A' + (B + C.comp (X + Polynomial.C (width fallback))) +
    Polynomial.C (E.eval 2)
  refine ⟨_, S, (ra.pair (rb.comp rc)).comp re, fun w => ?_⟩
  let z := w.length + 2 ^ depth σ N (load fallback w).2
  have len : w.length ≤ z := Nat.le_add_right ..
  have first := (pa w).trans (Bits.eval_mono A' len)
  have second := (pb w).trans (Bits.eval_mono B len)
  have work := (pc (load fallback w).2).trans (Bits.eval_mono C
    (show width (load fallback w).2 + 2 ^ depth σ N (load fallback w).2 ≤ z + width fallback by
      have := load_width fallback w; unfold z; omega))
  have last := pe ((load fallback w).1, check σ N judge (load fallback w).2)
  simp only [width_bit, width_pair, show (1 : ℕ) + 1 = 2 from rfl] at last
  change 2 * width w + a w + (b w + c (load fallback w).2) +
    e ((load fallback w).1, check σ N judge (load fallback w).2) ≤ S.eval z
  simp only [S, width_word, eval_add, eval_mul, eval_ofNat, eval_X, eval_comp, eval_C]
  omega

theorem digits (n : ℕ) : 2 ^ n.size ≤ 2 * (n + 1) := by
  cases h : n.size with
  | zero => simp; omega
  | succ a =>
    have le : 2 ^ a ≤ n := Nat.lt_size.mp (by omega)
    rw [pow_succ]
    omega

noncomputable def overhead (c : ℕ) : Polynomial ℕ := X + 8 * (X + Polynomial.C (c + 1)) ^ 2

theorem scale_word (fallback : A) (σ N : A → ℕ) (small : ∀ p, N p ≤ width p) (w : Word) :
    w.length + 2 ^ depth σ N (load fallback w).2 ≤
      2 ^ σ (load fallback w).2 * (overhead (width fallback)).eval w.length := by
  let p := (load fallback w).2
  have le : N p ≤ w.length + width fallback := (small p).trans (load_width fallback w)
  have size : 2 ^ width (N p) ≤ 8 * (w.length + (width fallback + 1)) ^ 2 := by
    rw [width_nat, pow_succ, mul_comm 2 (Nat.size _), pow_mul]
    have cap : 2 ^ (N p).size ≤ 2 * (w.length + (width fallback + 1)) :=
      (digits _).trans (by omega)
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cap 2)).trans_eq (by ring)
  simp only [depth, pow_add, overhead, eval_add, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]
  rw [mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ size)

theorem upper (fallback : A) {σ N : A → ℕ} (hσ : Small (id : A → A) σ)
    (hN : On (id : A → A) N) (small : ∀ p, N p ≤ width p)
    {judge : A × List Word → Bool} (hj : Poly judge) :
    ∃ t, ∃ a : ℕ, ∃ P : Polynomial ℕ, Runs (solve fallback σ N judge) t ∧
      ∀ w, t w ≤ 2 ^ (a * σ (load fallback w).2) * P.eval w.length := by
  obtain ⟨t, P, program, paid⟩ := run fallback hσ hN hj
  obtain ⟨a, stretch⟩ := Register.scale_poly P
  refine ⟨t, a, P.comp (overhead (width fallback)), program, fun w => ?_⟩
  apply (paid w).trans
  apply (Bits.eval_mono _ (scale_word fallback σ N small w)).trans
  rw [eval_comp, mul_comm a, pow_mul]
  exact stretch _ _ (Nat.pow_pos (by decide))

theorem machine (fallback : A) (σ N : A → ℕ)
    (hσ : Small (id : A → A) σ) (hN : On (id : A → A) N) (small : ∀ p, N p ≤ width p)
    {judge : A × List Word → Bool} (hj : Poly judge) :
    ∃ (m : Model) (a : ℕ) (P : Polynomial ℕ), ∀ w : Word,
      Halts m w (solve fallback σ N judge w)
        (2 ^ (a * σ (load fallback w).2) * P.eval w.length) := by
  obtain ⟨t, c, P, program, paid⟩ := upper fallback hσ hN small hj
  obtain ⟨q, m, clock⟩ := SingleTape.raw_clock program
  obtain ⟨a, stretch⟩ := Register.scale_poly q
  refine ⟨m, a * c, q.comp (X + P), fun w => SingleTape.weaken (clock w) ?_⟩
  let b := 2 ^ (c * σ (load fallback w).2)
  have pb : 0 < b := Nat.pow_pos (by decide)
  have size : w.length + t w ≤ b * ((X + P).eval w.length) := by
    rw [eval_add, eval_X, mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ pb) (paid w)
  refine (Bits.eval_mono q size).trans ((stretch _ _ pb).trans_eq ?_)
  rw [eval_comp, mul_assoc, mul_comm a, pow_mul]

end

end B0022

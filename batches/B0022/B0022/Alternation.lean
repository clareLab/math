module

public import B0022.Sweep
public import B0022.Driver
import Mathlib.Tactic.Ring

@[expose] public section

namespace B0022.Alternation
open B0013 B0013.Bits B0013.Wide.Uniform B0022.Statements Finset
open B0012.Statements (bound)
open B0013.Register (Seed stream pairs level)

def reach (d t : ℕ) (p : LabelledInstance) : ℕ := d * bound (oddCount t p.1) d t + oddCount t p.1

def extent (p : LabelledInstance) : ℕ := p.1.length

def admits (d t : ℕ) (p : LabelledInstance) : Bool :=
  p.1.all (fun j => decide (j ∈ List.range (2 * t))) &&
    Raw.legal d (p.1.map fun _ => (false, false), p.2)

def roundGameCheck (d t : ℕ) (q : LabelledInstance × List Word) : Bool :=
  admits d t q.1 && !(sweep q.1 (pairs q.2) (List.range t) (q.1.1.map fun _ => false))

theorem admits_iff {d t : ℕ} {p : LabelledInstance} : admits d t p = true ↔ LabelLegal d t p := by
  simp [admits, Raw.legal, LabelLegal, List.all_eq_true]

theorem member_poly (xs : List ℕ) : Poly (fun j : ℕ => decide (j ∈ xs)) :=
  ((Poly.fst.eq Poly.snd).any.comp (Poly.ident.pair (Poly.const xs))).congr
    fun j => Bool.eq_iff_iff.mpr (by simp)

theorem admits_poly (d t : ℕ) : Poly (admits d t) := by
  have bounded : Poly (fun p : LabelledInstance =>
      p.1.all fun j => decide (j ∈ List.range (2 * t))) :=
    ((member_poly _).comp Poly.snd).all.comp (Poly.ident.pair Poly.fst)
  have clauses : Poly (fun p : LabelledInstance =>
      Raw.legal d (p.1.map fun _ => (false, false), p.2)) :=
    (Register.legal_poly d).comp
      (((Poly.const (A := ℕ) ((false, false) : Raw.QuantTag)).map.comp Poly.fst).pair Poly.snd)
  exact bounded.and clauses

theorem roundGameCheck_poly (d t : ℕ) : Poly (roundGameCheck d t) := by
  have init : Poly (fun p : LabelledInstance => p.1.map fun _ => false) :=
    (Poly.const (A := ℕ) false).map.comp Poly.fst
  exact ((admits_poly d t).comp Poly.fst).and ((sweep_poly (List.range t)).comp
    ((Poly.fst.pair (Register.pairs_poly.comp Poly.snd)).pair (init.comp Poly.fst))).neg

theorem flat_count (P : ℕ → Prop) [DecidablePred P] (l : List ℕ) :
    l.flatMap (fun j => if P j then [false] else []) =
      unary (l.filter fun j => decide (P j)).length := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    by_cases h : P j
    · simp [h, ih, unary, List.replicate_succ]
    simp [h, ih]

theorem odd_small (t : ℕ) :
    PolyUnaryFrom (id : LabelledInstance → LabelledInstance) (fun p => oddCount t p.1) := by
  have emit : Poly (fun j : ℕ => if decide (j ∈ odds t) then [false] else ([] : Word)) :=
    (member_poly _).ite (Poly.const _) (Poly.const _)
  exact ⟨_, emit.flatMap.comp Poly.fst, fun p => by
    simpa [oddCount] using flat_count (fun j => j ∈ odds t) p.1⟩

theorem bound_small {x : LabelledInstance → ℕ}
    (hx : PolyUnaryFrom (id : LabelledInstance → LabelledInstance) x) (d : ℕ) :
    ∀ t, PolyUnaryFrom (id : LabelledInstance → LabelledInstance) (fun p => bound (x p) d t)
  | 0 => (PolyUnaryFrom.const 1).congr fun _ => rfl
  | t + 1 => ((((PolyUnaryFrom.const 2).mul
      (hx.add ((PolyUnaryFrom.const d).mul (bound_small hx d t)))).add
      (PolyUnaryFrom.const 1)).pow d).congr fun _ => rfl

theorem reach_small (d t : ℕ) :
    PolyUnaryFrom (id : LabelledInstance → LabelledInstance) (reach d t) :=
  ((PolyUnaryFrom.const d).mul (bound_small (odd_small t) d t)).add (odd_small t)

theorem extent_poly : PolyFrom (id : LabelledInstance → LabelledInstance) extent :=
  ⟨_, Poly.length.comp Poly.fst, fun _ => rfl⟩

theorem extent_le (p : LabelledInstance) : extent p ≤ width p := by
  rw [extent, width_pair]
  exact (length_le_width _).trans (Nat.le_add_right ..)

theorem round_depth_spec (d t : ℕ) (p : LabelledInstance) :
    0 < depth (reach d t) extent p ∧
      2 ^ reach d t p * p.1.length < 2 ^ depth (reach d t) extent p := by
  rw [depth, extent, width_nat, pow_add]
  refine ⟨by omega, Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by decide))⟩
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem cover {s N R : ℕ} (pos : 0 < s) (big : 2 ^ R * N < 2 ^ s) :
    ∀ I : Finset ℕ, (∀ i ∈ I, i < N) → I.card ≤ R →
      ∀ a : B0012.Statements.Assignment, ∃ z ∈ pairs (level s), ∀ i ∈ I, stream z i = a i := by
  intro I hI hc a
  obtain ⟨b, hb, hit⟩ := Register.rows pos big I hI hc a
  simp only [Register.family, Finset.mem_image, List.mem_toFinset] at hb
  obtain ⟨z, hz, rfl⟩ := hb
  exact ⟨z, hz, hit⟩

theorem sweep_lose {d t : ℕ} {p : LabelledInstance} (lg : LabelLegal d t p) :
    sweep p (pairs (level (depth (reach d t) extent p))) (List.range t)
      (p.1.map fun _ => false) = true ↔ ¬ RoundGameTrue t p := by
  have idx : ∀ c ∈ p.2, ∀ l ∈ c, l.1 < p.1.length := fun c hc => (lg.2 c hc).2
  rw [sweep_iff idx _ _ (by simp), values_init, RoundGameTrue, not_not]
  refine lose_on_iff (cover (round_depth_spec d t p).1 (round_depth_spec d t p).2)
    (fun c hc => (lg.2 c (List.mem_toFinset.mp hc)).1) (Nat.le_add_right ..)
    (Nat.le_add_left ..) (labelPrefix t p.1) _ (by simp [labelPrefix]) (exist_prefix t p.1) ?_
  intro b hb i hi
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb
  simp only [labelBlock, mem_union, mem_filter, mem_range] at hi
  rcases hi with h | h <;> exact h.1

theorem word_eq (p : LabelledInstance) : labelledWord p = Bits.encode p := rfl

theorem accepts_iff {d t : ℕ} (w : Word) :
    solve (([], []) : LabelledInstance) (reach d t) extent (roundGameCheck d t) w = true ↔
      RoundGameAccepts d t w := by
  unfold solve load unpack
  rcases h : (Bits.decode w : Option LabelledInstance) with _ | p
  · simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨p, e, -⟩
    have d' := (decode_eq_some (x := p)).mpr e
    rw [h] at d'
    cases d'
  have e : labelledWord p = w := decode_eq_some.mp h
  simp only [Bool.true_and, roundGameCheck, Bool.and_eq_true, Bool.not_eq_true', admits_iff]
  constructor
  · rintro ⟨lg, ch⟩
    refine ⟨p, e, lg, ?_⟩
    intro nt
    have := (sweep_lose lg).mpr (not_not.mpr nt)
    rw [ch] at this
    cases this
  rintro ⟨q, eq, lg, tt⟩
  have same : q = p := Bits.encode_injective (α := LabelledInstance) (eq.trans e.symm)
  subst same
  refine ⟨lg, ?_⟩
  cases ch : sweep q (pairs (level (depth (reach d t) extent q))) (List.range t)
      (q.1.map fun _ => false)
  · rfl
  exact absurd ((sweep_lose lg).mp ch) (not_not.mpr tt)

theorem count_eq (w : Word) :
    decodedOdd w = oddLabels (load (([], []) : LabelledInstance) w).2 := by
  unfold decodedOdd load unpack
  rcases h : (Bits.decode w : Option LabelledInstance) with _ | p
  · have no : ¬ ∃ p, labelledWord p = w := by
      rintro ⟨p, rfl⟩
      rw [word_eq, Bits.decode_encode] at h
      cases h
    split
    · rename_i ex
      exact absurd ex no
    rfl
  have e : labelledWord p = w := decode_eq_some.mp h
  split
  swap
  · rename_i no
    exact absurd ⟨p, e⟩ no
  rename_i ex
  have same : ex.choose = p :=
    Bits.encode_injective (α := LabelledInstance) (ex.choose_spec.trans e.symm)
  rw [same]

theorem reach_le {d : ℕ} (hd : 1 ≤ d) (t : ℕ) (p : LabelledInstance) :
    reach d t p ≤ (d * growth d t + 1) * (oddLabels p + 1) ^ (d ^ t) := by
  have kk := oddCount_le t p
  have X1 : (oddCount t p.1 + 1) ^ (d ^ t) ≤ (oddLabels p + 1) ^ (d ^ t) :=
    Nat.pow_le_pow_left (by omega) _
  have one : oddLabels p + 1 ≤ (oddLabels p + 1) ^ (d ^ t) :=
    Nat.le_self_pow (pow_ne_zero _ (by omega)) _
  have b1 := (bound_le hd (oddCount t p.1) t).trans (Nat.mul_le_mul_left (growth d t) X1)
  have b2 : d * bound (oddCount t p.1) d t ≤ d * (growth d t * (oddLabels p + 1) ^ (d ^ t)) :=
    Nat.mul_le_mul_left _ b1
  have e : (d * growth d t + 1) * (oddLabels p + 1) ^ (d ^ t) =
      d * (growth d t * (oddLabels p + 1) ^ (d ^ t)) + (oddLabels p + 1) ^ (d ^ t) := by ring
  rw [reach, e]
  omega

theorem solver : RoundGameSolver := by
  intro d t hd
  obtain ⟨m, a, P, run⟩ := machine (([], []) : LabelledInstance) (reach d t) extent
    (reach_small d t) extent_poly extent_le (roundGameCheck_poly d t)
  refine ⟨m, a * (d * growth d t + 1), P, fun w => ⟨_, SingleTape.weaken (run w) ?_, accepts_iff w⟩⟩
  rw [count_eq, mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (reach_le hd t _)))

end B0022.Alternation

module

public import B0022.Statements.Main
public import B0022.Driver

@[expose] public section

namespace B0022
open B0013 B0013.Bits B0013.Wide.Uniform B0013.Statements B0022.Statements Finset

def twoUniversalRadius (d k : ℕ) : ℕ := (d + 1) * (k + 1) ^ (d - 1)

def spread (d : ℕ) (p : Instance) : ℕ := twoUniversalRadius d (Raw.existCount p)

def extent (p : Instance) : ℕ := p.1.length

def twoBlocks (p : Instance) : Bool := p.1.all fun t => !t.1

def twoGameCheck (d : ℕ) (q : Instance × List Word) : Bool :=
  twoBlocks q.1 && Register.gameCheck d q.1 q.2

theorem twoUniversalRadius_le {d k b : ℕ} (two : 2 ≤ d) (cap : b ≤ k) :
    radius b d ≤ twoUniversalRadius d k ∧ k ≤ twoUniversalRadius d k := by
  have one : k + 1 ≤ (k + 1) ^ (d - 1) := Nat.le_self_pow (by omega) _
  have mono : (b + 1) ^ (d - 1) ≤ (k + 1) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
  exact ⟨(count_order b d).trans (Nat.mul_le_mul (by omega) mono),
    (Nat.le_succ k).trans (one.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))⟩

theorem depth_spec (d : ℕ) (p : Instance) :
    0 < depth (spread d) extent p ∧
      2 ^ spread d p * p.1.length < 2 ^ depth (spread d) extent p := by
  rw [depth, extent, width_nat, pow_add]
  refine ⟨by omega, Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by decide))⟩
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem tail_step {p : Instance} (tb : TwoBlocks p) (b u v : Assignment) :
    step b (Raw.tailPair p.1) u v = b := by
  have none : ∀ c : Bool, ∀ i, i ∉ Raw.mark p.1 (true, c) := by
    intro c i hi
    rw [Raw.member] at hi
    exact absurd (tb _ (List.mem_of_getElem? hi)) (by simp)
  funext i
  simp [step, put, Raw.tailPair, none]

theorem twoBlocks_iff (p : Instance) : twoBlocks p = true ↔ TwoBlocks p := by
  simp [twoBlocks, TwoBlocks, List.all_eq_true]

theorem falseOn_iff {d : ℕ} (two : 2 ≤ d) {p : Instance} (valid : Raw.legal d p = true)
    (tb : TwoBlocks p) :
    Register.FalseOn (Register.family (depth (spread d) extent p)) p ↔ ¬ TwoGameTrue p := by
  let S := Register.family (depth (spread d) extent p)
  let a := fun _ : ℕ => false
  let l := Raw.headPair p.1
  have left : l.2.card ≤ Raw.existCount p := Nat.le_add_right ..
  obtain ⟨small, mid⟩ := twoUniversalRadius_le two left
  have cov : UniversalOn S p.1.length (spread d p) :=
    Register.rows (depth_spec d p).1 (depth_spec d p).2
  obtain ⟨w, idx⟩ := Raw.well_formed.mp valid
  constructor
  · rintro ⟨y, hy, all⟩ h
    obtain ⟨x, hx⟩ := h y
    obtain ⟨b, hb, first⟩ :=
      Register.reply (A := l.2) cov (left.trans mid) (filter_subset _ _) (fun i => x i.val)
    obtain ⟨u, hu, last⟩ := all b hb
    have result := last u hu
    rw [tail_step tb, step, first, Register.ordinary] at result
    exact result hx
  intro h
  have lose : Lose p.2.toFinset [l] a := by
    simp only [TwoGameTrue, not_forall, not_exists] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, fun x => (falsified_iff _ _).mpr (hy x)⟩
  obtain ⟨u, hu, bad⟩ := (inner_rows (q := l) w idx
    (fun I hi hc => cov I hi (hc.trans small))).mp lose
  refine ⟨u, hu, fun x _ => ⟨u, hu, fun v _ => ?_⟩⟩
  rw [tail_step tb, step, ← Register.ordinary]
  exact bad _

theorem spread_poly (d : ℕ) : PolyUnaryFrom (id : Instance → Instance) (spread d) :=
  (PolyUnaryFrom.const _).mul ((Register.existCount_poly.add (.const 1)).pow _)

theorem extent_poly : PolyFrom (id : Instance → Instance) extent :=
  ⟨_, Poly.length.comp Poly.fst, fun _ => rfl⟩

theorem extent_le (p : Instance) : extent p ≤ width p := by
  rw [extent, Raw.bit_length]
  omega

theorem twoGameCheck_poly (d : ℕ) : Poly (twoGameCheck d) := by
  have each : Poly (fun q : Instance × Raw.QuantTag => !q.2.1) := Poly.snd.first.neg
  have tb : Poly twoBlocks := (each.all.comp (Poly.ident.pair Poly.fst)).congr fun _ => rfl
  exact ((tb.comp Poly.fst).and (Register.gameCheck_poly d)).congr fun _ => rfl

theorem accepts_iff {d : ℕ} (two : 2 ≤ d) (w : Word) :
    solve (([], []) : Instance) (spread d) extent (twoGameCheck d) w = true ↔
      TwoGameAccepts d w := by
  unfold solve load unpack
  rcases h : (Bits.decode w : Option Instance) with _ | p
  · simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨p, e, -⟩
    have d' := (decode_eq_some (x := p)).mpr e
    rw [h] at d'
    cases d'
  have e : instanceWord p = w := decode_eq_some.mp h
  simp only [Bool.true_and, twoGameCheck, Register.gameCheck, Bool.and_eq_true, Bool.not_eq_true',
    twoBlocks_iff]
  constructor
  · rintro ⟨tb, valid, ch⟩
    refine ⟨p, e, Raw.legal_iff.mp valid, tb, ?_⟩
    by_contra nt
    have := (Register.refutes_iff valid _).mpr ((falseOn_iff two valid tb).mpr nt)
    rw [ch] at this
    cases this
  rintro ⟨q, eq, lg, tb, tt⟩
  have same : q = p := Bits.encode_injective (α := Instance) (eq.trans e.symm)
  subst same
  have valid := Raw.legal_iff.mpr lg
  refine ⟨tb, valid, ?_⟩
  cases ch : Register.refutes q (Register.pairs (Register.level _))
  · rfl
  exact absurd ((falseOn_iff two valid tb).mp ((Register.refutes_iff valid _).mp ch)) (by
    simpa using tt)

theorem decodedCount_eq (w : Word) : decodedCount w = Raw.existCount (Register.load w).2 := by
  unfold decodedCount
  rcases h : (Bits.decode w : Option Instance) with _ | p
  · have no : ¬ ∃ p, instanceWord p = w := by
      rintro ⟨p, rfl⟩
      rw [← Raw.encode_eq, Bits.decode_encode] at h
      cases h
    rw [dite_eq_right no]
    simp [Register.load, Bits.unpack, h, Raw.existCount, Raw.headPair, Raw.tailPair, Raw.mark,
      tagged]
  have e : instanceWord p = w := by
    rw [← Raw.encode_eq]
    exact Bits.decode_eq_some.mp h
  have ex : ∃ p, instanceWord p = w := ⟨p, e⟩
  have same : ex.choose = p := Bits.encode_injective (by
    rw [Raw.encode_eq, Raw.encode_eq, ex.choose_spec, e])
  rw [dite_eq_left ex, same]
  simp only [Register.load, Bits.unpack, h]
  rfl

theorem solver : TwoGameSolver := by
  intro d two
  obtain ⟨m, a, P, run⟩ := machine (([], []) : Instance) (spread d) extent
    (spread_poly d) extent_poly extent_le (twoGameCheck_poly d)
  refine ⟨m, a * (d + 1), P, fun w => ⟨_, SingleTape.weaken (run w) ?_, accepts_iff two w⟩⟩
  rw [decodedCount_eq, mul_assoc]
  rfl

end B0022

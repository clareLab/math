module

public import B0022.Statements.Main
public import B0022.Driver

@[expose] public section

namespace B0022
open B0013 B0013.Bits B0013.Wide.Uniform B0013.Statements B0022.Statements Finset

def twoStrength (d k : ℕ) : ℕ := (d + 1) * (k + 1) ^ (d - 1)

def spread (d : ℕ) (p : Raw.Packet) : ℕ := twoStrength d (Raw.budget p)

def extent (p : Raw.Packet) : ℕ := p.1.length

def twoBlocks (p : Raw.Packet) : Bool := p.1.all fun t => !t.1

def twoJudge (d : ℕ) (q : Raw.Packet × List Word) : Bool :=
  twoBlocks q.1 && Register.judge d q.1 q.2

theorem twoStrength_le {d k b : ℕ} (two : 2 ≤ d) (cap : b ≤ k) :
    radius b d ≤ twoStrength d k ∧ k ≤ twoStrength d k := by
  have one : k + 1 ≤ (k + 1) ^ (d - 1) := Nat.le_self_pow (by omega) _
  have mono : (b + 1) ^ (d - 1) ≤ (k + 1) ^ (d - 1) := Nat.pow_le_pow_left (by omega) _
  exact ⟨(count_order b d).trans (Nat.mul_le_mul (by omega) mono),
    (Nat.le_succ k).trans (one.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))⟩

theorem depth_enough (d : ℕ) (p : Raw.Packet) :
    0 < depth (spread d) extent p ∧
      2 ^ spread d p * p.1.length < 2 ^ depth (spread d) extent p := by
  rw [depth, extent, width_nat, pow_add]
  refine ⟨by omega, Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by decide))⟩
  exact (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem reply {S : Finset Assignment} {N r : ℕ} (cov : UniversalOn S N r)
    {A : Finset ℕ} (le : A.card ≤ r) (sub : A ⊆ range N) (x : ↥A → Bool) :
    ∃ b ∈ S, ∀ a, put a A b = fill a A x := by
  obtain ⟨b, hb, hit⟩ := cov A (fun _ h => mem_range.mp (sub h)) le
    (fill (fun _ => false) A x)
  refine ⟨b, hb, fun a => ?_⟩
  funext i
  by_cases inside : i ∈ A
  · simpa [put, fill, inside] using hit i inside
  simp [put, fill, inside]

theorem ordinary (A : Finset ℕ) (x a : Assignment) :
    fill a A (fun i => x i.val) = put a A x := by
  funext i
  by_cases inside : i ∈ A <;> simp [fill, put, inside]

theorem tail_step {p : Raw.Packet} (tb : TwoBlocks p) (b u v : Assignment) :
    step b (Raw.tailPair p.1) u v = b := by
  have none : ∀ c : Bool, ∀ i, i ∉ Raw.mark p.1 (true, c) := by
    intro c i hi
    rw [Raw.member] at hi
    exact absurd (tb _ (List.mem_of_getElem? hi)) (by simp)
  funext i
  simp [step, put, Raw.tailPair, none]

theorem twoBlocks_iff (p : Raw.Packet) : twoBlocks p = true ↔ TwoBlocks p := by
  simp [twoBlocks, TwoBlocks, List.all_eq_true]

theorem misses_iff {d : ℕ} (two : 2 ≤ d) {p : Raw.Packet} (valid : Raw.legal d p = true)
    (tb : TwoBlocks p) :
    Register.Misses (Register.family (depth (spread d) extent p)) p ↔ ¬ TwoGameTrue p := by
  let S := Register.family (depth (spread d) extent p)
  let a := fun _ : ℕ => false
  let l := Raw.headPair p.1
  have left : l.2.card ≤ Raw.budget p := Nat.le_add_right ..
  obtain ⟨small, mid⟩ := twoStrength_le two left
  have cov : UniversalOn S p.1.length (spread d p) :=
    Register.rows (depth_enough d p).1 (depth_enough d p).2
  obtain ⟨w, idx⟩ := Raw.well_formed.mp valid
  constructor
  · rintro ⟨y, hy, all⟩ h
    obtain ⟨x, hx⟩ := h y
    obtain ⟨b, hb, first⟩ :=
      reply (A := l.2) cov (left.trans mid) (filter_subset _ _) (fun i => x i.val)
    obtain ⟨u, hu, last⟩ := all b hb
    have result := last u hu
    rw [tail_step tb, step, first, ordinary] at result
    exact result hx
  intro h
  have lose : Lose p.2.toFinset [l] a := by
    simp only [TwoGameTrue, not_forall, not_exists] at h
    obtain ⟨y, hy⟩ := h
    exact ⟨y, fun x => (miss_iff _ _).mpr (hy x)⟩
  obtain ⟨u, hu, bad⟩ := (inner_rows (q := l) w idx
    (fun I hi hc => cov I hi (hc.trans small))).mp lose
  refine ⟨u, hu, fun x _ => ⟨u, hu, fun v _ => ?_⟩⟩
  rw [tail_step tb, step, ← ordinary]
  exact bad _

theorem spread_poly (d : ℕ) : Small (id : Raw.Packet → Raw.Packet) (spread d) :=
  (Small.const _).mul ((Register.budget_poly.add (.const 1)).pow _)

theorem extent_on : On (id : Raw.Packet → Raw.Packet) extent :=
  ⟨_, Poly.length.comp Poly.fst, fun _ => rfl⟩

theorem extent_le (p : Raw.Packet) : extent p ≤ width p := by
  rw [extent, Raw.bit_length]
  omega

theorem twoJudge_poly (d : ℕ) : Poly (twoJudge d) := by
  have each : Poly (fun q : Raw.Packet × Raw.Colour => !q.2.1) := Poly.snd.first.neg
  have tb : Poly twoBlocks := (each.all.comp (Poly.ident.pair Poly.fst)).congr fun _ => rfl
  exact ((tb.comp Poly.fst).and (Register.judge_poly d)).congr fun _ => rfl

theorem accepts_iff {d : ℕ} (two : 2 ≤ d) (w : Word) :
    solve (([], []) : Raw.Packet) (spread d) extent (twoJudge d) w = true ↔
      TwoGameAccepts d w := by
  unfold solve load unpack
  rcases h : (Bits.decode w : Option Raw.Packet) with _ | p
  · simp only [Bool.false_and, Bool.false_eq_true, false_iff]
    rintro ⟨p, e, -⟩
    have d' := (decode_eq_some (x := p)).mpr e
    rw [h] at d'
    cases d'
  have e : instanceWord p = w := decode_eq_some.mp h
  simp only [Bool.true_and, twoJudge, Register.judge, Bool.and_eq_true, Bool.not_eq_true',
    twoBlocks_iff]
  constructor
  · rintro ⟨tb, valid, ch⟩
    refine ⟨p, e, Raw.legal_iff.mp valid, tb, ?_⟩
    by_contra nt
    have := (Register.challenge_iff valid _).mpr ((misses_iff two valid tb).mpr nt)
    rw [ch] at this
    cases this
  rintro ⟨q, eq, lg, tb, tt⟩
  have same : q = p := Bits.encode_injective (α := Raw.Packet) (eq.trans e.symm)
  subst same
  have valid := Raw.legal_iff.mpr lg
  refine ⟨tb, valid, ?_⟩
  cases ch : Register.challenge q (Register.pairs (Register.level _))
  · rfl
  exact absurd ((misses_iff two valid tb).mp ((Register.challenge_iff valid _).mp ch)) (by
    simpa using tt)

theorem count_budget (w : Word) : decodedCount w = Raw.budget (Register.load w).2 := by
  unfold decodedCount
  rcases h : (Bits.decode w : Option Raw.Packet) with _ | p
  · have no : ¬ ∃ p, instanceWord p = w := by
      rintro ⟨p, rfl⟩
      rw [← Raw.encode_eq, Bits.decode_encode] at h
      cases h
    rw [dite_eq_right no]
    simp [Register.load, Bits.unpack, h, Raw.budget, Raw.headPair, Raw.tailPair, Raw.mark,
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
  obtain ⟨m, a, P, run⟩ := machine (([], []) : Raw.Packet) (spread d) extent
    (spread_poly d) extent_on extent_le (twoJudge_poly d)
  refine ⟨m, a * (d + 1), P, fun w => ⟨_, SingleTape.weaken (run w) ?_, accepts_iff two w⟩⟩
  rw [count_budget, mul_assoc]
  rfl

end B0022

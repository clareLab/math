module

public import B0180.Algorithm.Input
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Expression

def commuteCondition : Expression :=
  eq (perm (var 0) (perm (var 1) (var 2))) (perm (var 1) (perm (var 0) (var 2)))

def commuteBody : Statement := .ite commuteCondition .skip (.assign 3 1)

def commuteInner : Statement := .forRange 2 size commuteBody

def commuteMiddle : Statement := .forRange 1 dimension commuteInner

def commuteTest : Statement := .seq (.assign 3 0) (.forRange 0 dimension commuteMiddle)

theorem length_size : size.length = 2 := rfl

theorem length_dimension : dimension.length = 2 := rfl

variable {d n : ℕ} {s : Fin d → Equiv.Perm (Fin n)} {A M base : ℕ}

def Noncomm (s : Fin d → Equiv.Perm (Fin n)) (i j x : ℕ) : Prop :=
  ∃ (hi : i < d) (hj : j < d) (hx : x < n),
    s ⟨i, hi⟩ (s ⟨j, hj⟩ ⟨x, hx⟩) ≠ s ⟨j, hj⟩ (s ⟨i, hi⟩ ⟨x, hx⟩)

def Before (s : Fin d → Equiv.Perm (Fin n)) (i j x : ℕ) : Prop :=
  ∃ i' j' x', (i' < i ∨ (i' = i ∧ (j' < j ∨ (j' = j ∧ x' < x)))) ∧ Noncomm s i' j' x'

def FlagIs (σ : State) (P : Prop) : Prop := (P → σ.arrays 0 3 = 1) ∧ (¬ P → σ.arrays 0 3 = 0)

theorem before_succ (i j x : ℕ) : Before s i j (x + 1) ↔ Before s i j x ∨ Noncomm s i j x := by
  constructor
  · rintro ⟨i', j', x', hord, hnc⟩
    by_cases e : i' = i ∧ j' = j ∧ x' = x
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact Or.inr hnc
    · exact Or.inl ⟨i', j', x', by omega, hnc⟩
  · rintro (⟨i', j', x', hord, hnc⟩ | hnc)
    · exact ⟨i', j', x', by omega, hnc⟩
    · exact ⟨i, j, x, by omega, hnc⟩

theorem before_row (i j : ℕ) : Before s i j n ↔ Before s i (j + 1) 0 := by
  constructor
  · rintro ⟨i', j', x', hord, hnc⟩
    exact ⟨i', j', x', by omega, hnc⟩
  · rintro ⟨i', j', x', hord, hnc⟩
    obtain ⟨-, -, hx, -⟩ := id hnc
    exact ⟨i', j', x', by omega, hnc⟩

theorem before_col (i : ℕ) : Before s i d 0 ↔ Before s (i + 1) 0 0 := by
  constructor
  · rintro ⟨i', j', x', hord, hnc⟩
    exact ⟨i', j', x', by omega, hnc⟩
  · rintro ⟨i', j', x', hord, hnc⟩
    obtain ⟨-, hj, -, -⟩ := id hnc
    exact ⟨i', j', x', by omega, hnc⟩

theorem not_before_zero : ¬ Before s 0 0 0 := by
  rintro ⟨i', j', x', hord, -⟩
  omega

theorem before_end_iff : Before s d 0 0 ↔ ¬ PairwiseCommuting s := by
  constructor
  · rintro ⟨i, j, x, -, hi, hj, hx, hne⟩ hc
    apply hne
    have := congrArg (fun g : Equiv.Perm (Fin n) => g ⟨x, hx⟩) (hc ⟨i, hi⟩ ⟨j, hj⟩)
    simpa using this
  · intro hc
    by_contra hb
    apply hc
    intro i j
    refine Equiv.ext fun x => ?_
    by_contra hne
    exact hb ⟨i.1, j.1, x.1, by omega, i.2, j.2, x.2, by simpa using hne⟩

theorem write_ne {σ : State} {j i j' i' : ℕ} (v : ℤ) (h : j' ≠ j ∨ i' ≠ i) :
    (σ.write j i v).arrays j' i' = σ.arrays j' i' := by
  rw [State.write_arrays, ite_eq_right (by omega)]

theorem write_self {σ : State} (j i : ℕ) (v : ℤ) : (σ.write j i v).arrays j i = v := by
  rw [State.write_arrays, ite_eq_left ⟨rfl, rfl⟩]

theorem FlagIs.write {σ : State} {P : Prop} (h : FlagIs σ P) {k : ℕ} (hk : k ≠ 3) (v : ℤ) :
    FlagIs (σ.write 0 k v) P := by
  have e : (σ.write 0 k v).arrays 0 3 = σ.arrays 0 3 := write_ne v (Or.inr (Ne.symm hk))
  exact ⟨fun hp => e.trans (h.1 hp), fun hp => e.trans (h.2 hp)⟩

theorem FlagIs.congr {σ : State} {P Q : Prop} (h : FlagIs σ P) (e : P ↔ Q) : FlagIs σ Q :=
  ⟨fun hq => h.1 (e.2 hq), fun hq => h.2 fun hp => hq (e.1 hp)⟩

variable {σ : State}

theorem value_perm_perm (h : Input s σ) {a b c : Expression} {i j x : ℕ} (ha : a.value σ = i)
    (hb : b.value σ = j) (hc : c.value σ = x) (hi : i < d) (hj : j < d) (hx : x < n) :
    (perm a (perm b c)).value σ = ((s ⟨i, hi⟩ (s ⟨j, hj⟩ ⟨x, hx⟩)).1 : ℤ) :=
  (value_perm h ha (value_perm h hb hc hj hx) hi (s ⟨j, hj⟩ ⟨x, hx⟩).2).trans rfl

theorem safe_perm_perm (h : Input s σ) {a b c : Expression} {i j x : ℕ} (ha : a.value σ = i)
    (hb : b.value σ = j) (hc : c.value σ = x) (hi : i < d) (hj : j < d) (hx : x < n)
    (sa : a.Safe A M base σ) (sb : b.Safe A M base σ) (sc : c.Safe A M base σ)
    (hM : 2 + 2 * (d * n) ≤ M) (hbase : base = 2 + 2 * (d * n)) :
    (perm a (perm b c)).Safe A M base σ :=
  safe_perm h ha (value_perm h hb hc hj hx) hi (s ⟨j, hj⟩ ⟨x, hx⟩).2 sa
    (safe_perm h hb hc hj hx sb sc hM hbase) hM hbase

def CommuteState (s : Fin d → Equiv.Perm (Fin n)) (i j x : ℕ) (σ : State) : Prop :=
  σ.arrays 0 0 = i ∧ σ.arrays 0 1 = j ∧ σ.arrays 0 2 = x ∧ Input s σ ∧ FlagIs σ (Before s i j x)

theorem spec_commuteBody (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) {i j x : ℕ} (hi : i < d) (hj : j < d)
    (hx : x < n) :
    Spec A M base commuteBody (CommuteState s i j x)
      (fun σ => σ.arrays 0 0 = i ∧ σ.arrays 0 1 = j ∧ σ.arrays 0 2 = x ∧ Input s σ ∧
        FlagIs σ (Before s i j (x + 1))) 81 := by
  have hvals : ∀ τ, CommuteState s i j x τ →
      commuteCondition.Safe A M base τ ∧ commuteCondition.value τ =
        if s ⟨i, hi⟩ (s ⟨j, hj⟩ ⟨x, hx⟩) = s ⟨j, hj⟩ (s ⟨i, hi⟩ ⟨x, hx⟩) then 1 else 0 := by
    rintro τ ⟨h0, h1, h2, hin, -⟩
    have s0 := safe_var' (A := A) (M := M) (base := base) hA (by omega) h0 (by omega)
    have s1 := safe_var' (A := A) (M := M) (base := base) hA (by omega) h1 (by omega)
    have s2 := safe_var' (A := A) (M := M) (base := base) hA (by omega) h2 (by omega)
    have v0 := value_var' h0
    have v1 := value_var' h1
    have v2 := value_var' h2
    refine ⟨(safe_eq (by omega)).2 ⟨safe_perm_perm hin v0 v1 v2 hi hj hx s0 s1 s2 hM hbase,
      safe_perm_perm hin v1 v0 v2 hj hi hx s1 s0 s2 hM hbase⟩, ?_⟩
    rw [commuteCondition, value_eq, value_perm_perm hin v0 v1 v2 hi hj hx,
      value_perm_perm hin v1 v0 v2 hj hi hx]
    simp only [Nat.cast_inj, Fin.val_inj]
  refine (Spec.ite' (T₁ := 0) (T₂ := 8) (by decide) (fun τ hτ => (hvals τ hτ).1) ?_ ?_).of_le
    (by decide)
  · rintro τ ⟨hτ, hne⟩
    refine ⟨0, τ, .skip τ, le_rfl, hτ.1, hτ.2.1, hτ.2.2.1, hτ.2.2.2.1, ?_⟩
    have heq : s ⟨i, hi⟩ (s ⟨j, hj⟩ ⟨x, hx⟩) = s ⟨j, hj⟩ (s ⟨i, hi⟩ ⟨x, hx⟩) := by
      by_contra hc
      rw [(hvals τ hτ).2, ite_eq_right hc] at hne
      exact hne rfl
    refine hτ.2.2.2.2.congr ((before_succ i j x).trans ?_).symm
    refine ⟨fun h => h.elim id fun ⟨hi', hj', hx', hne'⟩ => absurd heq hne', fun h => Or.inl h⟩
  · refine Spec.assign' hA (by omega) (by decide) fun τ ⟨hτ, h0⟩ => ⟨by simp; omega, ?_⟩
    have hne : s ⟨i, hi⟩ (s ⟨j, hj⟩ ⟨x, hx⟩) ≠ s ⟨j, hj⟩ (s ⟨i, hi⟩ ⟨x, hx⟩) := by
      intro hc
      rw [(hvals τ hτ).2, ite_eq_left hc] at h0
      exact one_ne_zero h0
    obtain ⟨e0, e1, e2, hin, -⟩ := hτ
    refine ⟨(write_ne _ (Or.inr (by decide))).trans e0, (write_ne _ (Or.inr (by decide))).trans e1,
      (write_ne _ (Or.inr (by decide))).trans e2, hin.write 0 3 _, fun _ => ?_, fun hn => ?_⟩
    · rw [write_self]
      simp
    · exact absurd ((before_succ i j x).2 (Or.inr ⟨hi, hj, hx, hne⟩)) hn

theorem spec_commuteInner (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) {i j : ℕ} (hi : i < d) (hj : j < d) :
    Spec A M base commuteInner
      (fun σ => σ.arrays 0 0 = i ∧ σ.arrays 0 1 = j ∧ Input s σ ∧ FlagIs σ (Before s i j 0))
      (CommuteState s i j n) (110 * (n + 1)) := by
  refine (Spec.forRange' (I := CommuteState s i j) (N := n) (T := 81) hA (by omega) (by omega)
    (by decide) ?_ ?_ ?_).of_le (by rw [length_size]; omega)
  · rintro σ ⟨h0, h1, hin, hf⟩
    exact ⟨(write_ne _ (Or.inr (by decide))).trans h0, (write_ne _ (Or.inr (by decide))).trans h1,
      write_self _ _ _, hin.write _ _ _, hf.write (by decide) _⟩
  · rintro x σ hx ⟨h0, h1, h2, hin, -⟩
    exact ⟨h2, safe_size hin (by omega) (by omega) (by omega), value_size hin⟩
  · intro x hx
    refine (spec_commuteBody hA hM hdM hnM hbase hi hj hx).post ?_
    rintro σ ⟨h0, h1, h2, hin, hf⟩
    refine ⟨h2, (write_ne _ (Or.inr (by decide))).trans h0,
      (write_ne _ (Or.inr (by decide))).trans h1, ?_, hin.write _ _ _, hf.write (by decide) _⟩
    rw [write_self]
    norm_cast

theorem spec_commuteMiddle (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) {i : ℕ} (hi : i < d) :
    Spec A M base commuteMiddle
      (fun σ => σ.arrays 0 0 = i ∧ Input s σ ∧ FlagIs σ (Before s i 0 0))
      (fun σ => σ.arrays 0 0 = i ∧ σ.arrays 0 1 = d ∧ Input s σ ∧ FlagIs σ (Before s i d 0))
      (140 * (d + 1) * (n + 1)) := by
  refine (Spec.forRange' (I := fun j σ => σ.arrays 0 0 = i ∧ σ.arrays 0 1 = j ∧ Input s σ ∧
      FlagIs σ (Before s i j 0)) (N := d) (T := 110 * (n + 1)) hA (by omega) (by omega)
      (by decide)
    ?_ ?_ ?_).of_le (by rw [length_dimension]; nlinarith [Nat.zero_le (d * n)])
  · rintro σ ⟨h0, hin, hf⟩
    exact ⟨(write_ne _ (Or.inr (by decide))).trans h0, write_self _ _ _, hin.write _ _ _,
      hf.write (by decide) _⟩
  · rintro j σ hj ⟨h0, h1, hin, -⟩
    exact ⟨h1, safe_dimension hin (by omega) (by omega), value_dimension hin⟩
  · intro j hj
    refine (spec_commuteInner hA hM hdM hnM hbase hi hj).post ?_
    rintro σ ⟨h0, h1, h2, hin, hf⟩
    refine ⟨h1, (write_ne _ (Or.inr (by decide))).trans h0, ?_, hin.write _ _ _,
      (hf.congr (before_row i j)).write (by decide) _⟩
    rw [write_self]
    norm_cast

theorem spec_commuteOuter (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) :
    Spec A M base (.forRange 0 dimension commuteMiddle)
      (fun σ => Input s σ ∧ FlagIs σ (Before s 0 0 0))
      (fun σ => σ.arrays 0 0 = d ∧ Input s σ ∧ FlagIs σ (Before s d 0 0))
      (170 * (d + 1) ^ 2 * (n + 1)) := by
  refine (Spec.forRange' (I := fun i σ => σ.arrays 0 0 = i ∧ Input s σ ∧
      FlagIs σ (Before s i 0 0)) (N := d) (T := 140 * (d + 1) * (n + 1)) hA (by omega)
      (by omega) (by decide)
    ?_ ?_ ?_).of_le (by
      rw [length_dimension]
      nlinarith [Nat.zero_le (d * n), Nat.zero_le (d * d * n), Nat.zero_le (d * d)])
  · rintro σ ⟨hin, hf⟩
    exact ⟨write_self _ _ _, hin.write _ _ _, hf.write (by decide) _⟩
  · rintro i σ hi ⟨h0, hin, -⟩
    exact ⟨h0, safe_dimension hin (by omega) (by omega), value_dimension hin⟩
  · intro i hi
    refine (spec_commuteMiddle hA hM hdM hnM hbase hi).post ?_
    rintro σ ⟨h0, h1, hin, hf⟩
    refine ⟨h0, ?_, hin.write _ _ _, (hf.congr (before_col i)).write (by decide) _⟩
    rw [write_self]
    norm_cast

theorem spec_commuteTest (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) :
    Spec A M base commuteTest (Input s)
      (fun σ => Input s σ ∧ FlagIs σ (¬ PairwiseCommuting s)) (200 * (d + 1) ^ 2 * (n + 1)) := by
  have h1 := Spec.assign' (A := A) (M := M) (base := base) (k := 3) (e := 0)
    (P := Input s) (Q := fun σ => Input s σ ∧ FlagIs σ (Before s 0 0 0)) hA (by omega)
    (by decide) fun σ hin => ⟨by simp, hin.write _ _ _,
      fun h => absurd h not_before_zero, fun _ => by rw [write_self]; simp⟩
  refine ((h1.seq (spec_commuteOuter hA hM hdM hnM hbase)).post ?_).of_le ?_
  · rintro σ ⟨-, hin, hf⟩
    exact ⟨hin, hf.congr before_end_iff⟩
  · have : 1 ≤ (d + 1) ^ 2 * (n + 1) := Nat.one_le_iff_ne_zero.2
      (Nat.mul_ne_zero (pow_ne_zero _ (Nat.succ_ne_zero d)) (Nat.succ_ne_zero n))
    show 1 + 7 + 170 * (d + 1) ^ 2 * (n + 1) ≤ 200 * (d + 1) ^ 2 * (n + 1)
    nlinarith

end B0180.Ram

module

public import B0180.Algorithm.Commuting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Expression

def outputAddress (i y : Expression) : Expression := 2 + dimension * size + i * size + y

def copyBody : Statement := .writeMemory (outputAddress (var 0) (var 2)) (perm (var 0) (var 2))

def copyInner : Statement := .forRange 2 size copyBody

def copyOutput : Statement := .forRange 0 dimension copyInner

variable {d n : ℕ} {s : Fin d → Equiv.Perm (Fin n)} {A M base : ℕ} {σ : State}

theorem index_injective {i i' x x' : ℕ} (hx : x < n) (hx' : x' < n)
    (h : i * n + x = i' * n + x') : i = i' ∧ x = x' := by
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · have : i * n + x < i' * n + x' := by
      calc i * n + x < i * n + n := by omega
        _ = (i + 1) * n := by ring
        _ ≤ i' * n := Nat.mul_le_mul_right n hlt
        _ ≤ i' * n + x' := Nat.le_add_right _ _
    omega
  · exact ⟨rfl, by omega⟩
  · have : i' * n + x' < i * n + x := by
      calc i' * n + x' < i' * n + n := by omega
        _ = (i' + 1) * n := by ring
        _ ≤ i * n := Nat.mul_le_mul_right n hgt
        _ ≤ i * n + x := Nat.le_add_right _ _
    omega

theorem Input.writeMemory (h : Input s σ) {a : ℕ} (ha : 2 + d * n ≤ a) (v : ℤ) :
    Input s (σ.writeMemory a v) := by
  refine ⟨?_, ?_, fun i x => ?_⟩
  · rw [State.writeMemory_memory, ite_eq_right (by have := Nat.zero_le (d * n); omega)]
    exact h.dim
  · rw [State.writeMemory_memory, ite_eq_right (by have := Nat.zero_le (d * n); omega)]
    exact h.size
  · have := index_lt i.2 x.2
    rw [State.writeMemory_memory, ite_eq_right (by omega)]
    exact h.perm i x

def CopyState (s : Fin d → Equiv.Perm (Fin n)) (i x : ℕ) (σ : State) : Prop :=
  σ.arrays 0 0 = i ∧ σ.arrays 0 2 = x ∧ Input s σ ∧
    (∀ (i' : Fin d) (x' : Fin n), (i'.1 < i ∨ (i'.1 = i ∧ x'.1 < x)) →
      σ.memory (2 + d * n + i'.1 * n + x'.1) = ((s i' x').1 : ℤ))

theorem spec_copyBody (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) {i x : ℕ} (hi : i < d) (hx : x < n) :
    Spec A M base copyBody (CopyState s i x)
      (fun σ => σ.arrays 0 0 = i ∧ σ.arrays 0 2 = x ∧ Input s σ ∧
        (∀ (i' : Fin d) (x' : Fin n), (i'.1 < i ∨ (i'.1 = i ∧ x'.1 < x + 1)) →
          σ.memory (2 + d * n + i'.1 * n + x'.1) = ((s i' x').1 : ℤ))) 54 := by
  refine (Spec.writeMemory' (by decide) (by decide) fun τ ⟨h0, h2, hin, hout⟩ => ?_).of_le
    (by decide)
  have v0 := value_var' h0
  have v2 := value_var' h2
  have s0 := safe_var' (A := A) (M := M) (base := base) hA (by omega) h0 (by omega)
  have s2 := safe_var' (A := A) (M := M) (base := base) hA (by omega) h2 (by omega)
  have hlt := index_lt hi hx
  have hdn : n ≤ d * n := Nat.le_mul_of_pos_left n (by omega)
  have hd1 : d ≤ d * n := Nat.le_mul_of_pos_right d (by omega)
  have hval : (outputAddress (var 0) (var 2)).value τ = ((2 + d * n + i * n + x : ℕ) : ℤ) := by
    simp only [outputAddress, value_add, value_mul, value_ofNat, value_dimension hin,
      value_size hin, v0, v2]
    push_cast
    ring
  have hsafe : (outputAddress (var 0) (var 2)).Safe A M base τ := by
    have sd := safe_dimension (A := A) (M := M) hin (base := base) (by omega) (by omega)
    have sn := safe_size (A := A) (M := M) hin (base := base) (by omega) (by omega) (by omega)
    have hlt' : (i : ℤ) * n + x < (d : ℤ) * n := by exact_mod_cast hlt
    have hM' : 2 + 2 * ((d : ℤ) * n) ≤ M := by exact_mod_cast hM
    have h0' : (0 : ℤ) ≤ (i : ℤ) * n := by positivity
    have hx0 : (0 : ℤ) ≤ x := by positivity
    have hdn0 : (0 : ℤ) ≤ (d : ℤ) * n := by positivity
    simp only [outputAddress, safe_add, safe_mul, safe_ofNat, value_add, value_mul,
      value_ofNat, value_dimension hin, value_size hin, v0, v2, Nat.cast_ofNat]
    refine ⟨⟨⟨?_, ⟨sd, sn, ?_⟩, ?_⟩, ⟨s0, sn, ?_⟩, ?_⟩, s2, ?_⟩
    · omega
    · rw [abs_of_nonneg hdn0]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonneg h0']
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  refine ⟨hsafe, safe_perm hin v0 v2 hi hx s0 s2 hM hbase, by rw [hval]; positivity,
    by rw [hval, hbase]; push_cast; omega, ?_⟩
  rw [hval, Int.toNat_natCast, value_perm hin v0 v2 hi hx]
  refine ⟨h0, h2, hin.writeMemory (by omega) _, fun i' x' hord => ?_⟩
  rw [State.writeMemory_memory]
  by_cases he : i'.1 = i ∧ x'.1 = x
  · obtain ⟨e1, e2⟩ := he
    rw [ite_eq_left (by rw [e1, e2])]
    have : i' = ⟨i, hi⟩ := Fin.ext e1
    have : x' = ⟨x, hx⟩ := Fin.ext e2
    subst_vars
    rfl
  · rw [ite_eq_right fun heq => he (index_injective x'.2 hx (by omega))]
    exact hout i' x' (by omega)

theorem spec_copyInner (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) {i : ℕ} (hi : i < d) :
    Spec A M base copyInner
      (fun σ => σ.arrays 0 0 = i ∧ Input s σ ∧
        ∀ (i' : Fin d) (x' : Fin n), i'.1 < i →
          σ.memory (2 + d * n + i'.1 * n + x'.1) = ((s i' x').1 : ℤ))
      (CopyState s i n) (90 * (n + 1)) := by
  refine (Spec.forRange' (I := CopyState s i) (N := n) (T := 54) hA (by omega) (by omega)
    (by decide) ?_ ?_ ?_).of_le (by rw [length_size]; omega)
  · rintro σ ⟨h0, hin, hout⟩
    exact ⟨(write_ne _ (Or.inr (by decide))).trans h0, write_self _ _ _, hin.write _ _ _,
      fun i' x' hord => hout i' x' (by omega)⟩
  · rintro x σ hx ⟨h0, h2, hin, -⟩
    exact ⟨h2, safe_size hin (by omega) (by omega) (by omega), value_size hin⟩
  · intro x hx
    refine (spec_copyBody hA hM hdM hnM hbase hi hx).post ?_
    rintro σ ⟨h0, h2, hin, hout⟩
    refine ⟨h2, (write_ne _ (Or.inr (by decide))).trans h0, ?_, hin.write _ _ _, hout⟩
    rw [write_self]
    norm_cast

theorem spec_copyOutput (hA : 0 < A) (hM : 2 + 2 * (d * n) ≤ M) (hdM : d + 3 ≤ M)
    (hnM : n + 3 ≤ M) (hbase : base = 2 + 2 * (d * n)) :
    Spec A M base copyOutput (Input s)
      (fun σ => Input s σ ∧ ∀ (i : Fin d) (x : Fin n),
        σ.memory (2 + d * n + i.1 * n + x.1) = ((s i x).1 : ℤ))
      (130 * (d + 1) * (n + 1)) := by
  refine ((Spec.forRange' (I := fun i σ => σ.arrays 0 0 = i ∧ Input s σ ∧
      ∀ (i' : Fin d) (x' : Fin n), i'.1 < i →
        σ.memory (2 + d * n + i'.1 * n + x'.1) = ((s i' x').1 : ℤ)) (N := d)
      (T := 90 * (n + 1)) hA (by omega) (by omega) (by decide) ?_ ?_ ?_).post ?_).of_le
    (by rw [length_dimension]; nlinarith [Nat.zero_le (d * n)])
  · intro σ hin
    exact ⟨write_self _ _ _, hin.write _ _ _, fun i' _ h => absurd h (Nat.not_lt_zero _)⟩
  · rintro i σ hi ⟨h0, hin, -⟩
    exact ⟨h0, safe_dimension hin (by omega) (by omega), value_dimension hin⟩
  · intro i hi
    refine (spec_copyInner hA hM hdM hnM hbase hi).post ?_
    rintro σ ⟨h0, h2, hin, hout⟩
    refine ⟨h0, ?_, hin.write _ _ _, fun i' x' hord => hout i' x' (by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hord with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, x'.2⟩)⟩
    rw [write_self]
    norm_cast
  · rintro σ ⟨-, hin, hout⟩
    exact ⟨hin, fun i x => hout i x i.2⟩

end B0180.Ram

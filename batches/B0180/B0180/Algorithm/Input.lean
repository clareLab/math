module

public import B0180.Ram.Program
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

open B0041 B0041.Statements

namespace B0180.Ram

open B0041.Statements Expression

def dimension : Expression := .memory 0

def size : Expression := .memory 1

def perm (i y : Expression) : Expression := .memory (2 + i * size + y)

variable {d n : ℕ} {A M base : ℕ}

structure Input (s : Fin d → Equiv.Perm (Fin n)) (σ : State) : Prop where
  dim : σ.memory 0 = d
  size : σ.memory 1 = n
  perm : ∀ (i : Fin d) (x : Fin n), σ.memory (2 + i.1 * n + x.1) = ((s i x).1 : ℤ)

variable {s : Fin d → Equiv.Perm (Fin n)} {σ : State}

theorem Input.write (h : Input s σ) (j i : ℕ) (v : ℤ) : Input s (σ.write j i v) :=
  ⟨h.dim, h.size, h.perm⟩

theorem value_dimension (h : Input s σ) : dimension.value σ = d := by
  simp [dimension, h.dim]

theorem value_size (h : Input s σ) : size.value σ = n := by
  simp [size, h.size]

theorem safe_dimension (h : Input s σ) (hb : 1 ≤ base) (hd : d ≤ M) :
    dimension.Safe A M base σ := by
  simp only [dimension, safe_memory, safe_ofNat, value_ofNat]
  refine ⟨by omega, by simp, by simp; omega, ?_⟩
  simp only [Nat.cast_zero, Int.toNat_zero, h.dim, Nat.abs_cast]
  exact_mod_cast hd

theorem safe_size (h : Input s σ) (hb : 2 ≤ base) (hn : n ≤ M) (hM : 1 ≤ M) :
    size.Safe A M base σ := by
  simp only [size, safe_memory, safe_ofNat, value_ofNat]
  refine ⟨hM, by simp, by simp; omega, ?_⟩
  simp only [Nat.cast_one, Int.toNat_one, h.size, Nat.abs_cast]
  exact_mod_cast hn

theorem toNat_index (i y : ℕ) : (2 + (i : ℤ) * n + y).toNat = 2 + i * n + y := by
  rw [show (2 + (i : ℤ) * n + y) = ((2 + i * n + y : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast]

theorem value_perm (h : Input s σ) {a b : Expression} {i y : ℕ} (ha : a.value σ = i)
    (hb : b.value σ = y) (hi : i < d) (hy : y < n) :
    (perm a b).value σ = ((s ⟨i, hi⟩ ⟨y, hy⟩).1 : ℤ) := by
  simp only [perm, value_memory, value_add, value_mul, value_ofNat, value_size h, ha, hb,
    Nat.cast_ofNat]
  rw [toNat_index]
  exact h.perm ⟨i, hi⟩ ⟨y, hy⟩

theorem index_lt {i y : ℕ} (hi : i < d) (hy : y < n) : i * n + y < d * n := by
  calc i * n + y < i * n + n := by omega
    _ = (i + 1) * n := by ring
    _ ≤ d * n := Nat.mul_le_mul_right n hi

theorem safe_perm (h : Input s σ) {a b : Expression} {i y : ℕ} (ha : a.value σ = i)
    (hb : b.value σ = y) (hi : i < d) (hy : y < n) (sa : a.Safe A M base σ)
    (sb : b.Safe A M base σ) (hM : 2 + 2 * (d * n) ≤ M) (hbase : base = 2 + 2 * (d * n)) :
    (perm a b).Safe A M base σ := by
  have hlt := index_lt hi hy
  have hdn : n ≤ d * n := Nat.le_mul_of_pos_left n (by omega)
  have hlt' : (i : ℤ) * n + y < (d : ℤ) * n := by exact_mod_cast hlt
  have hdn' : (n : ℤ) ≤ (d : ℤ) * n := by exact_mod_cast hdn
  have hM' : 2 + 2 * ((d : ℤ) * n) ≤ M := by exact_mod_cast hM
  have hb' : (base : ℤ) = 2 + 2 * ((d : ℤ) * n) := by rw [hbase]; push_cast; ring
  have h0 : (0 : ℤ) ≤ (i : ℤ) * n := by positivity
  have hy0 : (0 : ℤ) ≤ y := by positivity
  have hsv : ((s ⟨i, hi⟩ ⟨y, hy⟩).1 : ℤ) < n := by exact_mod_cast (s ⟨i, hi⟩ ⟨y, hy⟩).2
  have hsize := safe_size (A := A) (M := M) h (base := base) (by rw [hbase]; omega)
    (le_trans hdn (by omega)) (by omega)
  have hv2 : (2 + a * size + b).value σ = 2 + (i : ℤ) * n + y := by
    simp only [value_add, value_mul, value_ofNat, value_size h, ha, hb, Nat.cast_ofNat]
  have hmem : σ.memory (2 + (i : ℤ) * n + y).toNat = ((s ⟨i, hi⟩ ⟨y, hy⟩).1 : ℤ) := by
    rw [toNat_index]
    exact h.perm ⟨i, hi⟩ ⟨y, hy⟩
  simp only [perm, safe_memory, hv2, hmem]
  simp only [safe_add, safe_mul, safe_ofNat, value_add, value_mul, value_ofNat, value_size h,
    ha, hb, Nat.cast_ofNat]
  refine ⟨⟨⟨?_, ⟨sa, hsize, ?_⟩, ?_⟩, sb, ?_⟩, ?_, ?_, ?_⟩
  · omega
  · rw [abs_of_nonneg h0]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega
  · omega
  · omega
  · rw [abs_of_nonneg (by positivity)]
    omega

theorem value_var' {k : ℕ} {v : ℤ} (h : σ.arrays 0 k = v) : (var k).value σ = v := h

theorem safe_var' (hA : 0 < A) {k : ℕ} (hk : k ≤ M) {i : ℕ} (h : σ.arrays 0 k = i)
    (hi : i ≤ M) : (var k).Safe A M base σ := by
  rw [safe_var hA hk, h, Nat.abs_cast]
  exact_mod_cast hi

end B0180.Ram

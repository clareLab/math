import B0003.Statements.Decoder

namespace B0003

open Statements

def toZ (b : Bool) : ZMod 2 := if b then 1 else 0

theorem toZ_xor (a b : Bool) : toZ (a ^^ b) = toZ a + toZ b := by cases a <;> cases b <;> decide

theorem toZ_inj {a b : Bool} (h : toZ a = toZ b) : a = b := by
  revert h; cases a <;> cases b <;> decide

theorem ext_val {n : ℕ} (x : Fin n → Bool) (i : Fin n) : ext x i.val = x i := by simp [ext]

theorem ext_of_lt {n : ℕ} (x : Fin n → Bool) {i : ℕ} (h : i < n) : ext x i = x ⟨i, h⟩ := by
  simp [ext, h]

theorem toZ_dot {n : ℕ} (p x : Fin n → Bool) :
    toZ (dot p x) = ∑ i : Fin n, toZ (p i) * toZ (x i) := by
  have (k : ℕ) : toZ (pre p x k) = ∑ i ∈ Finset.range k, toZ (ext p i) * toZ (ext x i) := by
    induction k with
    | zero => simp [pre, toZ]
    | succ k ih =>
      simp only [pre, toZ_xor, ih, Finset.sum_range_succ]
      cases ext p k <;> cases ext x k <;> rfl
  rw [dot, this, Finset.sum_range (fun i => toZ (ext p i) * toZ (ext x i))]
  simp only [ext_val]

theorem pre_succ {n : ℕ} (p x : Fin n → Bool) (i : ℕ) :
    pre p x (i + 1) = (pre p x i ^^ (ext p i && ext x i)) := rfl

theorem dot_xor_left {n : ℕ} (p p' x : Fin n → Bool) :
    dot (fun i => p i ^^ p' i) x = (dot p x ^^ dot p' x) :=
  toZ_inj (by simp [toZ_xor, toZ_dot, add_mul, Finset.sum_add_distrib])

theorem dot_comm {n : ℕ} (p x : Fin n → Bool) : dot p x = dot x p :=
  toZ_inj (by simp [toZ_dot, mul_comm])

theorem dot_xor_right {n : ℕ} (p x x' : Fin n → Bool) :
    dot p (fun i => x i ^^ x' i) = (dot p x ^^ dot p x') :=
  toZ_inj (by simp [toZ_xor, toZ_dot, mul_add, Finset.sum_add_distrib])

theorem dot_zero_left {n : ℕ} (x : Fin n → Bool) : dot (fun _ => false) x = false :=
  toZ_inj (by rw [toZ_dot]; simp [toZ])

theorem dot_zero_right {n : ℕ} (p : Fin n → Bool) : dot p (fun _ => false) = false := by
  rw [dot_comm, dot_zero_left]

theorem dot_congr_support {n : ℕ} (p x x' : Fin n → Bool)
    (h : ∀ i, p i = true → x i = x' i) : dot p x = dot p x' :=
  toZ_inj (by
    rw [toZ_dot, toZ_dot]
    exact Finset.sum_congr rfl fun i _ => by cases hp : p i <;> simp [toZ, h i, hp])

theorem dot_single {n : ℕ} (k : Fin n) (d : Fin n → Bool) :
    dot (fun i => decide (i = k)) d = d k :=
  toZ_inj (by rw [toZ_dot, Finset.sum_eq_single k] <;> simp_all [toZ])

theorem dot_update {n : ℕ} (v d : Fin n → Bool) (i : Fin n) (hv : v i = false) :
    dot (Function.update v i true) d = (dot v d ^^ d i) := by
  rw [← dot_single i d, ← dot_xor_left]
  congr 1; funext j; by_cases hj : j = i <;> simp [hj, hv]

theorem dot_comb {n : ℕ} (basis : List (Fin n → Bool)) (c : Fin basis.length → Bool)
    (v : Fin n → Bool) : dot (comb basis c) v = dot c (fun k => dot (basis.get k) v) :=
  toZ_inj (by simp only [comb, toZ_dot, Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact
    Finset.sum_comm)

theorem sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem sgn_mul_self (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

theorem abs_sgn (a : Bool) : |sgn a| = 1 := by cases a <;> simp [sgn]

end B0003

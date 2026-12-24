module

public import B0082.Polynomial.Truncated
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

namespace B0082

open MvPolynomial

variable {F : Type*} [Field F]

def IsBounded (d : ℕ) (i j : Fin 2) (E : ℤ) (a : MvPolynomial (Fin 2) F) : Prop :=
  ∀ μ ∈ a.support, (μ i : ℤ) ≤ E + d * μ j

namespace IsBounded

variable {d : ℕ} {i j : Fin 2} {E E' : ℤ} {a b : MvPolynomial (Fin 2) F}

theorem mono (ha : IsBounded d i j E a) (h : E ≤ E') : IsBounded d i j E' a :=
  fun μ hμ => (ha μ hμ).trans (by linarith)

theorem zero : IsBounded d i j E (0 : MvPolynomial (Fin 2) F) := by
  intro μ hμ
  simp at hμ

theorem add (ha : IsBounded d i j E a) (hb : IsBounded d i j E b) :
    IsBounded d i j E (a + b) := by
  classical
  intro μ hμ
  rcases Finset.mem_union.1 (support_add hμ) with h | h
  · exact ha μ h
  · exact hb μ h

theorem mul (ha : IsBounded d i j E a) (hb : IsBounded d i j E' b) :
    IsBounded d i j (E + E') (a * b) := by
  classical
  intro μ hμ
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul a b hμ)
  have h1 := ha x hx
  have h2 := hb y hy
  simp only [Finsupp.add_apply, Nat.cast_add]
  linarith

theorem C (c : F) : IsBounded d i j 0 (MvPolynomial.C c) := by
  classical
  intro μ hμ
  rw [MvPolynomial.C_apply] at hμ
  have := support_monomial_subset hμ
  rw [Finset.mem_singleton] at this
  subst this
  simp

theorem C_mul (c : F) (ha : IsBounded d i j E a) : IsBounded d i j E (MvPolynomial.C c * a) := by
  have := (C (d := d) (i := i) (j := j) c).mul ha
  rwa [zero_add] at this

theorem neg (ha : IsBounded d i j E a) : IsBounded d i j E (-a) := by
  have := C_mul (-1 : F) ha
  simpa using this

theorem sub (ha : IsBounded d i j E a) (hb : IsBounded d i j E b) :
    IsBounded d i j E (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg
theorem one : IsBounded d i j 0 (1 : MvPolynomial (Fin 2) F) := by
  simpa using C (d := d) (i := i) (j := j) (1 : F)

theorem pow (ha : IsBounded d i j E a) (n : ℕ) : IsBounded d i j (n * E) (a ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul ha
    convert this using 1
    push_cast
    ring

theorem sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin 2) F}
    (hf : ∀ k ∈ s, IsBounded d i j E (f k)) : IsBounded d i j E (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

theorem prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial (Fin 2) F}
    (hf : ∀ k ∈ s, IsBounded d i j E (f k)) :
    IsBounded d i j (s.card * E) (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have := (hf x (Finset.mem_insert_self x s)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    convert this using 1
    push_cast
    ring

theorem X_pow_mul_X_pow (hij : i ≠ j) (a b : ℕ) :
    IsBounded d i j ((a : ℤ) - d * b) (X i ^ a * X j ^ b : MvPolynomial (Fin 2) F) := by
  classical
  intro μ hμ
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul] at hμ
  have := support_monomial_subset hμ
  rw [Finset.mem_singleton] at this
  subst this
  simp [hij, Ne.symm hij]

theorem X_pow_left (hij : i ≠ j) (a : ℕ) :
    IsBounded d i j (a : ℤ) (X i ^ a : MvPolynomial (Fin 2) F) := by
  simpa using X_pow_mul_X_pow (F := F) (d := d) hij a 0

theorem X_pow_right (hij : i ≠ j) (b : ℕ) :
    IsBounded d i j (-(d * b : ℤ)) (X j ^ b : MvPolynomial (Fin 2) F) := by
  simpa using X_pow_mul_X_pow (F := F) (d := d) hij 0 b

end IsBounded

variable {m : ℕ}

def IsBoundedTruncated (d : ℕ) (i j : Fin 2) (E : ℤ) (r : Truncated (MvPolynomial (Fin 2) F) m) :
    Prop :=
  ∀ k, IsBounded d i j E (Truncated.coeff k r)

namespace IsBoundedTruncated

variable {d : ℕ} {i j : Fin 2} {E E' : ℤ} {r s : Truncated (MvPolynomial (Fin 2) F) m}

theorem mono (hr : IsBoundedTruncated d i j E r) (h : E ≤ E') : IsBoundedTruncated d i j E' r :=
  fun k => (hr k).mono h

theorem add (hr : IsBoundedTruncated d i j E r) (hs : IsBoundedTruncated d i j E s) :
    IsBoundedTruncated d i j E (r + s) := fun k => by
  rw [Truncated.coeff_add]
  exact (hr k).add (hs k)

theorem zero : IsBoundedTruncated d i j E (0 : Truncated (MvPolynomial (Fin 2) F) m) :=
  fun k => by
    rw [Truncated.coeff_zero]
    exact IsBounded.zero

theorem mul (hr : IsBoundedTruncated d i j E r) (hs : IsBoundedTruncated d i j E' s) :
    IsBoundedTruncated d i j (E + E') (r * s) := fun k => by
  by_cases hk : k < m
  · rw [Truncated.coeff_mul hk]
    exact IsBounded.sum _ fun x _ => (hr x.1).mul (hs x.2)
  · rw [Truncated.coeff_of_le (by omega)]
    exact IsBounded.zero

theorem sum {ι : Type*} (t : Finset ι) {f : ι → Truncated (MvPolynomial (Fin 2) F) m}
    (hf : ∀ k ∈ t, IsBoundedTruncated d i j E (f k)) :
    IsBoundedTruncated d i j E (∑ k ∈ t, f k) := fun k => by
  rw [Truncated.coeff_sum]
  exact IsBounded.sum _ fun x hx => hf x hx k

theorem const {a : MvPolynomial (Fin 2) F} (ha : IsBounded d i j E a) :
    IsBoundedTruncated d i j E (Truncated.const a : Truncated (MvPolynomial (Fin 2) F) m) :=
  fun k => by
    rw [Truncated.coeff_const]
    split_ifs
    · exact ha
    · exact IsBounded.zero

theorem one : IsBoundedTruncated d i j 0 (1 : Truncated (MvPolynomial (Fin 2) F) m) := by
  rw [← Truncated.const_one]
  exact const IsBounded.one

theorem var : IsBoundedTruncated d i j 0 (Truncated.var (MvPolynomial (Fin 2) F) m) := by
  intro k
  rcases k with _ | k
  · have := Truncated.coeff_zero_var_mul (R := MvPolynomial (Fin 2) F) (m := m) 1
    rw [mul_one] at this
    rw [this]
    exact IsBounded.zero
  · have := Truncated.coeff_var_mul (R := MvPolynomial (Fin 2) F) (m := m) k 1
    rw [mul_one] at this
    rw [this, Truncated.coeff_one]
    split_ifs
    · exact IsBounded.one
    · exact IsBounded.zero
    · exact IsBounded.zero

theorem map_C (r : Truncated F m) :
    IsBoundedTruncated d i j 0 (Truncated.map (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F) r) :=
  fun k => by
    rw [Truncated.coeff_map]
    exact IsBounded.C _

end IsBoundedTruncated

def IsBoundedMatrix (d : ℕ) (i j : Fin 2) (E : ℤ)
    (M : Matrix (Fin 2) (Fin 2) (Truncated (MvPolynomial (Fin 2) F) m)) : Prop :=
  ∀ a b, IsBoundedTruncated d i j E (M a b)

namespace IsBoundedMatrix

variable {d : ℕ} {i j : Fin 2} {E E' : ℤ}
  {M N : Matrix (Fin 2) (Fin 2) (Truncated (MvPolynomial (Fin 2) F) m)}

theorem mono (hM : IsBoundedMatrix d i j E M) (h : E ≤ E') : IsBoundedMatrix d i j E' M :=
  fun a b => (hM a b).mono h

theorem add (hM : IsBoundedMatrix d i j E M) (hN : IsBoundedMatrix d i j E N) :
    IsBoundedMatrix d i j E (M + N) := fun a b => (hM a b).add (hN a b)

theorem mul (hM : IsBoundedMatrix d i j E M) (hN : IsBoundedMatrix d i j E' N) :
    IsBoundedMatrix d i j (E + E') (M * N) := fun a b => by
  rw [Matrix.mul_apply]
  exact IsBoundedTruncated.sum _ fun l _ => (hM a l).mul (hN l b)

theorem one : IsBoundedMatrix d i j 0
    (1 : Matrix (Fin 2) (Fin 2) (Truncated (MvPolynomial (Fin 2) F) m)) := fun a b => by
  by_cases hab : a = b
  · subst hab
    rw [Matrix.one_apply_eq]
    exact IsBoundedTruncated.one
  · rw [Matrix.one_apply_ne hab]
    exact IsBoundedTruncated.zero

theorem single (a b : Fin 2) {r : Truncated (MvPolynomial (Fin 2) F) m}
    (hr : IsBoundedTruncated d i j E r) : IsBoundedMatrix d i j E (Matrix.single a b r) :=
  fun a' b' => by
    rw [Matrix.single_apply]
    split_ifs
    · exact hr
    · exact IsBoundedTruncated.zero

theorem map_C (M : Matrix (Fin 2) (Fin 2) (Truncated F m)) :
    IsBoundedMatrix d i j 0
      ((Truncated.map (MvPolynomial.C : F →+* MvPolynomial (Fin 2) F)).mapMatrix M) :=
  fun _ _ => IsBoundedTruncated.map_C _

end IsBoundedMatrix

end B0082

module

public import B0127.Positivity.FreeStar

@[expose] public section

namespace B0127

open MonoidAlgebra FreeStarAlgebra

abbrev Poly (W : Type) : Type := List (ℕ × List W)

namespace Poly

variable {W : Type}

noncomputable def val (p : Poly W) : FreeStarAlgebra W :=
  (p.map fun t => Complex.I ^ t.1 • word t.2).sum

theorem val_nil : val ([] : Poly W) = 0 := rfl

theorem val_cons (t : ℕ × List W) (p : Poly W) :
    val (t :: p) = Complex.I ^ t.1 • word t.2 + val p := by
  simp [val]

theorem val_append (p q : Poly W) : val (p ++ q) = val p + val q := by
  simp [val]

def mul (p q : Poly W) : Poly W := p.flatMap fun s => q.map fun t => (s.1 + t.1, s.2 ++ t.2)

theorem val_map_mul (s : ℕ × List W) (q : Poly W) :
    val (q.map fun t => (s.1 + t.1, s.2 ++ t.2)) = (Complex.I ^ s.1 • word s.2) * val q := by
  induction q with
  | nil => rw [List.map_nil, val_nil, mul_zero]
  | cons t q ih =>
    rw [List.map_cons, val_cons, val_cons, ih, mul_add, word_append, pow_add, smul_mul_smul_comm]

theorem val_mul (p q : Poly W) : val (mul p q) = val p * val q := by
  induction p with
  | nil => simp [mul, val_nil]
  | cons s p ih =>
    rw [mul, List.flatMap_cons, val_append, val_map_mul, ← mul, ih, val_cons, add_mul]

def star (p : Poly W) : Poly W := p.map fun t => (3 * t.1, t.2.reverse)

theorem star_I_pow (u : ℕ) : (starRingEnd ℂ) (Complex.I ^ u) = Complex.I ^ (3 * u) := by
  rw [map_pow, Complex.conj_I, pow_mul]
  congr 1
  rw [pow_succ, Complex.I_sq]
  ring

theorem val_star (p : Poly W) : val (star p) = Star.star (val p) := by
  induction p with
  | nil => simp [star, val_nil]
  | cons t p ih =>
    rw [star, List.map_cons, val_cons, ← star, ih, val_cons, star_add, star_smul, star_word]
    congr 2
    exact (star_I_pow t.1).symm

def unit (u : ℕ) (p : Poly W) : Poly W := p.map fun t => (u + t.1, t.2)

theorem val_unit (u : ℕ) (p : Poly W) : val (unit u p) = Complex.I ^ u • val p := by
  induction p with
  | nil => simp [unit, val_nil]
  | cons t p ih =>
    rw [unit, List.map_cons, val_cons, ← unit, ih, val_cons, smul_add, smul_smul, pow_add]

def rep (n : ℕ) (p : Poly W) : Poly W := (List.range n).flatMap fun _ => p

theorem val_rep (n : ℕ) (p : Poly W) : val (rep n p) = (n : ℂ) • val p := by
  induction n with
  | zero => simp [rep, val_nil]
  | succ n ih =>
    rw [rep, List.range_succ, List.flatMap_append, val_append, ← rep, ih]
    simp [add_smul]

def one : Poly W := [(0, [])]

theorem val_one : val (one : Poly W) = 1 := by
  simp [one, val, word_nil]

def ofWord (s : List W) : Poly W := [(0, s)]

theorem val_ofWord (s : List W) : val (ofWord s) = word s := by
  simp [ofWord, val]

theorem val_sum (l : List (Poly W)) : val l.flatten = (l.map val).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.flatten_cons, val_append, ih, List.map_cons, List.sum_cons]

variable [DecidableEq W]

def count (p : Poly W) (u : ℕ) (s : List W) : ℕ :=
  (p.map fun t => if t.1 % 4 = u ∧ t.2 = s then 1 else 0).sum

theorem count_nil (u : ℕ) (s : List W) : count ([] : Poly W) u s = 0 := rfl

theorem count_cons (t : ℕ × List W) (p : Poly W) (u : ℕ) (s : List W) :
    count (t :: p) u s = (if t.1 % 4 = u ∧ t.2 = s then 1 else 0) + count p u s := by
  simp [count]

theorem I_pow_eq (u : ℕ) :
    Complex.I ^ u = ((if u % 4 = 0 then 1 else 0 : ℕ) : ℂ) - ((if u % 4 = 2 then 1 else 0 : ℕ) : ℂ)
      + (((if u % 4 = 1 then 1 else 0 : ℕ) : ℂ) - ((if u % 4 = 3 then 1 else 0 : ℕ) : ℂ)) *
        Complex.I := by
  have key : Complex.I ^ u = Complex.I ^ (u % 4) := by
    conv_lhs => rw [← Nat.div_add_mod u 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [key]
  have h : u % 4 < 4 := Nat.mod_lt u (by norm_num)
  generalize u % 4 = r at h ⊢
  rcases r with _ | _ | _ | _ | r
  · simp
  · simp
  · simp [pow_succ, Complex.I_mul_I]
  · simp [pow_succ, Complex.I_mul_I]
  · omega

noncomputable def coeffOf (p : Poly W) (s : List W) : ℂ :=
  ((count p 0 s : ℂ) - count p 2 s) + ((count p 1 s : ℂ) - count p 3 s) * Complex.I

theorem coeff_word (s s' : List W) :
    (word s : FreeStarAlgebra W).coeff (FreeMonoid.ofList s') = if s = s' then 1 else 0 := by
  classical
  rw [word, coeff_single, Finsupp.single_apply]
  by_cases h : s = s'
  · simp [h]
  · have h' : FreeMonoid.ofList s ≠ FreeMonoid.ofList s' := fun e =>
      h (by simpa using congrArg FreeMonoid.toList e)
    simp [h, h']

theorem coeff_val (p : Poly W) (s : List W) :
    (val p).coeff (FreeMonoid.ofList s) = coeffOf p s := by
  induction p with
  | nil => simp [val_nil, coeffOf, count_nil]
  | cons t p ih =>
    rw [val_cons, coeff_add, Finsupp.add_apply, coeff_smul_apply, coeff_word, ih, coeffOf,
      coeffOf, count_cons, count_cons, count_cons, count_cons, I_pow_eq t.1]
    by_cases h : t.2 = s
    · simp only [h, and_true, ↓reduceIte, smul_eq_mul, mul_one]
      push_cast
      ring
    · simp only [h, and_false, ↓reduceIte, smul_eq_mul, mul_zero]
      push_cast
      ring

theorem count_eq_zero (p : Poly W) (u : ℕ) (s : List W) (h : ∀ t ∈ p, t.2 ≠ s) :
    count p u s = 0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rw [count_cons, ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')]
    simp [h t List.mem_cons_self]

def Eqv (p q : Poly W) : Bool :=
  (p ++ q).all fun t => decide (count p 0 t.2 + count q 2 t.2 = count q 0 t.2 + count p 2 t.2 ∧
    count p 1 t.2 + count q 3 t.2 = count q 1 t.2 + count p 3 t.2)

theorem coeffOf_eq_iff (p q : Poly W) (s : List W) : coeffOf p s = coeffOf q s ↔
    (count p 0 s + count q 2 s = count q 0 s + count p 2 s ∧
      count p 1 s + count q 3 s = count q 1 s + count p 3 s) := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [coeffOf, Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
      Complex.sub_im, Complex.natCast_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.mul_im] at hre him
    constructor
    · have : ((count p 0 s + count q 2 s : ℕ) : ℝ) = ((count q 0 s + count p 2 s : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    · have : ((count p 1 s + count q 3 s : ℕ) : ℝ) = ((count q 1 s + count p 3 s : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : ((count p 0 s : ℂ) + count q 2 s) = (count q 0 s : ℂ) + count p 2 s := by
      exact_mod_cast h1
    have h2' : ((count p 1 s : ℂ) + count q 3 s) = (count q 1 s : ℂ) + count p 3 s := by
      exact_mod_cast h2
    rw [coeffOf, coeffOf]
    linear_combination h1' + Complex.I * h2'

theorem val_eq_iff_coeffOf (p q : Poly W) : val p = val q ↔ ∀ s, coeffOf p s = coeffOf q s := by
  constructor
  · intro h s
    rw [← coeff_val, ← coeff_val, h]
  · intro h
    rw [← coeff_inj]
    ext m
    rw [← FreeMonoid.ofList_toList m, coeff_val, coeff_val, h]

theorem eqv_iff (p q : Poly W) : Eqv p q = true ↔ val p = val q := by
  rw [val_eq_iff_coeffOf, Eqv, List.all_eq_true]
  constructor
  · intro h s
    by_cases hs : ∃ t ∈ p ++ q, t.2 = s
    · obtain ⟨t, ht, rfl⟩ := hs
      exact (coeffOf_eq_iff p q t.2).mpr (of_decide_eq_true (h t ht))
    · push Not at hs
      have hp : ∀ t ∈ p, t.2 ≠ s := fun t ht => hs t (List.mem_append_left _ ht)
      have hq : ∀ t ∈ q, t.2 ≠ s := fun t ht => hs t (List.mem_append_right _ ht)
      simp [coeffOf, count_eq_zero p _ s hp, count_eq_zero q _ s hq]
  · intro h t _
    exact decide_eq_true ((coeffOf_eq_iff p q t.2).mp (h t.2))

end Poly

end B0127

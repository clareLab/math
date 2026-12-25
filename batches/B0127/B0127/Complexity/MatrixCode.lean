module

public import B0127.Complexity.Primrec
public import B0127.Complexity.Relations
public import B0127.Ultraproduct.Lifting
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace B0127

open Primrec
open scoped Matrix

abbrev MatCode : Type := List (ℕ × ℕ × ℕ)

namespace MatCode

variable (N : ℕ)

noncomputable def unitM (r s : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  if h : r < N ∧ s < N then Matrix.single ⟨r, h.1⟩ ⟨s, h.2⟩ 1 else 0

noncomputable def valM (M : MatCode) : Matrix (Fin N) (Fin N) ℂ :=
  (M.map fun t => Complex.I ^ t.1 • unitM N t.2.1 t.2.2).sum

def mul (M M' : MatCode) : MatCode :=
  M.flatMap fun t => M'.flatMap fun t' =>
    if t.2.2 = t'.2.1 ∧ t.2.2 < N then [(t.1 + t'.1, t.2.1, t'.2.2)] else []

def star (M : MatCode) : MatCode := M.map fun t => (3 * t.1, t.2.2, t.2.1)

def unit (u : ℕ) (M : MatCode) : MatCode := M.map fun t => (u + t.1, t.2)

def rep (k : ℕ) (M : MatCode) : MatCode := (List.range k).flatMap fun _ => M

def one : MatCode := (List.range N).map fun r => (0, r, r)

def count (K : ℕ) (M : MatCode) : ℕ :=
  (M.map fun t => if t.2.1 = t.2.2 ∧ t.2.1 < N ∧ t.1 % 4 = K then 1 else 0).sum

variable {N}

theorem valM_nil : valM N [] = 0 := rfl

theorem valM_cons (t : ℕ × ℕ × ℕ) (M : MatCode) :
    valM N (t :: M) = Complex.I ^ t.1 • unitM N t.2.1 t.2.2 + valM N M := by
  simp [valM]

theorem valM_append (M M' : MatCode) : valM N (M ++ M') = valM N M + valM N M' := by
  simp [valM]

theorem unitM_of_not {r s : ℕ} (h : ¬ (r < N ∧ s < N)) : unitM N r s = 0 := by
  unfold unitM
  rw [dite_eq_right h]

theorem unitM_mul (r s r' s' : ℕ) :
    unitM N r s * unitM N r' s' = if s = r' ∧ s < N then unitM N r s' else 0 := by
  by_cases h : r < N ∧ s < N
  · by_cases h' : r' < N ∧ s' < N
    · by_cases e : s = r'
      · subst e
        rw [ite_eq_left ⟨rfl, h.2⟩]
        unfold unitM
        rw [dite_eq_left h, dite_eq_left h', dite_eq_left ⟨h.1, h'.2⟩,
          Matrix.single_mul_single_same, mul_one]
      · rw [ite_eq_right (fun hc => e hc.1)]
        unfold unitM
        rw [dite_eq_left h, dite_eq_left h']
        rw [Matrix.single_mul_single_of_ne]
        exact fun hh => e (congrArg Fin.val hh)
    · rw [unitM_of_not h', mul_zero]
      split_ifs with hc
      · exact (unitM_of_not fun hh => h' ⟨hc.1 ▸ hc.2, hh.2⟩).symm
      · rfl
  · rw [unitM_of_not h, zero_mul]
    split_ifs with hc
    · exact (unitM_of_not fun hh => h ⟨hh.1, hc.2⟩).symm
    · rfl

theorem valM_flatMap_mul (t : ℕ × ℕ × ℕ) (M' : MatCode) :
    valM N (M'.flatMap fun t' =>
      if t.2.2 = t'.2.1 ∧ t.2.2 < N then [(t.1 + t'.1, t.2.1, t'.2.2)] else []) =
      (Complex.I ^ t.1 • unitM N t.2.1 t.2.2) * valM N M' := by
  induction M' with
  | nil => simp [valM_nil]
  | cons t' M' ih' =>
    rw [List.flatMap_cons, valM_append, ih', valM_cons, mul_add]
    congr 1
    rw [smul_mul_smul_comm, unitM_mul, ← pow_add]
    split_ifs with hc
    · rw [valM_cons, valM_nil, add_zero]
    · rw [valM_nil, smul_zero]

theorem valM_mul (M M' : MatCode) : valM N (mul N M M') = valM N M * valM N M' := by
  induction M with
  | nil => simp [mul, valM_nil]
  | cons t M ih =>
    rw [mul, List.flatMap_cons, valM_append, ← mul, ih, valM_cons, add_mul, valM_flatMap_mul]

theorem unitM_conjTranspose (r s : ℕ) : (unitM N r s)ᴴ = unitM N s r := by
  by_cases h : r < N ∧ s < N
  · unfold unitM
    rw [dite_eq_left h, dite_eq_left ⟨h.2, h.1⟩]
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases h1 : (⟨r, h.1⟩ : Fin N) = b <;> by_cases h2 : (⟨s, h.2⟩ : Fin N) = a <;>
      simp [h1, h2]
  · rw [unitM_of_not h, unitM_of_not fun hh => h ⟨hh.2, hh.1⟩, Matrix.conjTranspose_zero]

theorem valM_star (M : MatCode) : valM N (star M) = (valM N M)ᴴ := by
  induction M with
  | nil => simp [star, valM_nil]
  | cons t M ih =>
    rw [star, List.map_cons, valM_cons, ← star, ih, valM_cons, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, unitM_conjTranspose, Complex.star_def, Poly.star_I_pow]

theorem valM_unit (u : ℕ) (M : MatCode) : valM N (unit u M) = Complex.I ^ u • valM N M := by
  induction M with
  | nil => simp [unit, valM_nil]
  | cons t M ih =>
    rw [unit, List.map_cons, valM_cons, ← unit, ih, valM_cons, smul_add, smul_smul, pow_add]

theorem valM_rep (k : ℕ) (M : MatCode) : valM N (rep k M) = (k : ℂ) • valM N M := by
  induction k with
  | zero => simp [rep, valM_nil]
  | succ k ih =>
    rw [rep, List.range_succ, List.flatMap_append, valM_append, ← rep, ih]
    simp [add_smul]

theorem valM_one : valM N (one N) = 1 := by
  rw [one, valM, List.map_map, list_sum_map_range]
  ext a b
  simp only [Function.comp_apply, pow_zero, one_smul, Matrix.sum_apply, Matrix.one_apply]
  unfold unitM
  simp only [Fin.is_lt, and_self, dite_true, Fin.eta, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

theorem trace_unitM (r s : ℕ) :
    Matrix.trace (unitM N r s) = if r = s ∧ r < N then 1 else 0 := by
  by_cases h : r < N ∧ s < N
  · unfold unitM
    rw [dite_eq_left h]
    by_cases e : r = s
    · subst e
      rw [ite_eq_left ⟨rfl, h.1⟩, Matrix.trace_single_eq_same]
    · rw [ite_eq_right (fun hc => e hc.1)]
      rw [Matrix.trace_single_eq_of_ne]
      exact fun hh => e (congrArg Fin.val hh)
  · rw [unitM_of_not h, Matrix.trace_zero, ite_eq_right]
    rintro ⟨rfl, hr⟩
    exact h ⟨hr, hr⟩

theorem re_trace_valM (M : MatCode) :
    (Matrix.trace (valM N M)).re = (count N 0 M : ℝ) - count N 2 M := by
  induction M with
  | nil => simp [valM_nil, count]
  | cons t M ih =>
    rw [valM_cons, Matrix.trace_add, Complex.add_re, ih, Matrix.trace_smul, trace_unitM]
    simp only [count, List.map_cons, List.sum_cons, Nat.cast_add]
    by_cases hd : t.2.1 = t.2.2 ∧ t.2.1 < N
    · rw [ite_eq_left hd, smul_eq_mul, mul_one, Poly.I_pow_eq]
      have e0 : (if t.2.1 = t.2.2 ∧ t.2.1 < N ∧ t.1 % 4 = 0 then 1 else 0 : ℕ) =
          if t.1 % 4 = 0 then 1 else 0 := by
        by_cases h0 : t.1 % 4 = 0 <;> simp [h0, hd, hd.1 ▸ hd.2]
      have e2 : (if t.2.1 = t.2.2 ∧ t.2.1 < N ∧ t.1 % 4 = 2 then 1 else 0 : ℕ) =
          if t.1 % 4 = 2 then 1 else 0 := by
        by_cases h2 : t.1 % 4 = 2 <;> simp [h2, hd, hd.1 ▸ hd.2]
      rw [e0, e2]
      simp only [Complex.add_re, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.sub_im, Complex.natCast_im, mul_zero, mul_one,
        sub_self, add_zero]
      ring
    · rw [ite_eq_right hd, smul_zero, Complex.zero_re]
      have e0 : (if t.2.1 = t.2.2 ∧ t.2.1 < N ∧ t.1 % 4 = 0 then 1 else 0 : ℕ) = 0 :=
        ite_eq_right fun hc => hd ⟨hc.1, hc.2.1⟩
      have e2 : (if t.2.1 = t.2.2 ∧ t.2.1 < N ∧ t.1 % 4 = 2 then 1 else 0 : ℕ) = 0 :=
        ite_eq_right fun hc => hd ⟨hc.1, hc.2.1⟩
      rw [e0, e2]
      simp

theorem primrec_mul : Primrec fun x : ℕ × MatCode × MatCode => mul x.1 x.2.1 x.2.2 := by
  have hc : PrimrecPred fun z : ((ℕ × MatCode × MatCode) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ) =>
      z.1.2.2.2 = z.2.2.1 ∧ z.1.2.2.2 < z.1.1.1 :=
    Primrec.primrecPred ((Primrec.and.comp
      (primrec_decide_eq (snd.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp snd)))
      (primrec_decide_lt (snd.comp (snd.comp (snd.comp fst))) (fst.comp (fst.comp fst)))).of_eq
        fun _ => by simp [Bool.decide_and])
  exact (list_flatMap (fst.comp snd) (list_flatMap (snd.comp (snd.comp fst))
    (Primrec.ite hc (list_cons.comp (Primrec.pair
      (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp snd))
      (Primrec.pair (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp snd))))
      (const [])) (const [])).to₂).to₂).of_eq fun _ => rfl

theorem primrec_star : Primrec star :=
  (list_map Primrec.id (Primrec.pair (nat_mul.comp (const 3) (fst.comp snd))
    (Primrec.pair (snd.comp (snd.comp snd)) (fst.comp (snd.comp snd)))).to₂).of_eq fun _ => rfl

theorem primrec_unit : Primrec₂ unit :=
  (list_map snd (Primrec.pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (snd.comp snd)).to₂).of_eq fun _ => rfl

theorem primrec_rep : Primrec₂ rep :=
  (list_flatMap (list_range.comp fst) (snd.comp fst).to₂).of_eq fun _ => rfl

theorem primrec_one : Primrec one :=
  (list_map list_range (Primrec.pair (const 0) (Primrec.pair snd snd)).to₂).of_eq fun _ => rfl

theorem primrec_count : Primrec fun x : ℕ × ℕ × MatCode => count x.1 x.2.1 x.2.2 := by
  have hc : PrimrecPred fun z : (ℕ × ℕ × MatCode) × (ℕ × ℕ × ℕ) =>
      z.2.2.1 = z.2.2.2 ∧ z.2.2.1 < z.1.1 ∧ z.2.1 % 4 = z.1.2.1 :=
    Primrec.primrecPred ((Primrec.and.comp
      (primrec_decide_eq (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
      (Primrec.and.comp (primrec_decide_lt (fst.comp (snd.comp snd)) (fst.comp fst))
        (primrec_decide_eq (nat_mod.comp (fst.comp snd) (const 4))
          (fst.comp (snd.comp fst))))).of_eq fun _ => by simp [Bool.decide_and])
  exact (list_sum (list_map (snd.comp snd) (Primrec.ite hc (const 1) (const 0)).to₂)).of_eq
    fun _ => rfl

end MatCode

end B0127

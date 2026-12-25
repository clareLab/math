module

public import B0127.Complexity.Primrec
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace B0127

open Primrec Polynomial
open scoped Matrix

abbrev PolyCode : Type := List (ℕ × ℕ × ℕ × ℕ)

namespace PolyCode

section Value

variable {R : Type*} [CommRing R]

noncomputable def unitMatrix (N r c : ℕ) : Matrix (Fin N) (Fin N) R :=
  if h : r < N ∧ c < N then Matrix.single ⟨r, h.1⟩ ⟨c, h.2⟩ 1 else 0

noncomputable def val (N : ℕ) (z : R) (M : PolyCode) : Matrix (Fin N) (Fin N) R :=
  (M.map fun t => ((-1) ^ t.1 * z ^ t.2.2.2) • unitMatrix N t.2.1 t.2.2.1).sum

noncomputable def sval (z : R) (M : PolyCode) : R :=
  (M.map fun t => (-1) ^ t.1 * z ^ t.2.2.2).sum

end Value

def mul (N : ℕ) (M M' : PolyCode) : PolyCode :=
  M.flatMap fun t => M'.flatMap fun t' =>
    if t.2.2.1 = t'.2.1 ∧ t.2.2.1 < N then [(t.1 + t'.1, t.2.1, t'.2.2.1, t.2.2.2 + t'.2.2.2)]
    else []

def transpose (M : PolyCode) : PolyCode := M.map fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2)

def sign (s : ℕ) (M : PolyCode) : PolyCode := M.map fun t => (s + t.1, t.2)

def rep (k : ℕ) (M : PolyCode) : PolyCode := (List.range k).flatMap fun _ => M

def one (N : ℕ) : PolyCode := (List.range N).map fun r => (0, r, r, 0)

def scal (m M : PolyCode) : PolyCode :=
  m.flatMap fun s => M.map fun t => (s.1 + t.1, t.2.1, t.2.2.1, s.2.2.2 + t.2.2.2)

def place (r c : ℕ) (m : PolyCode) : PolyCode := m.map fun t => (t.1, r, c, t.2.2.2)

def entry (r c : ℕ) (M : PolyCode) : PolyCode :=
  M.flatMap fun t => if t.2.1 = r ∧ t.2.2.1 = c then [(t.1, 0, 0, t.2.2.2)] else []

def cnt (M : PolyCode) (k : ℕ × ℕ × ℕ) (p : ℕ) : ℕ :=
  (M.map fun t => if t.2 = k ∧ t.1 % 2 = p then 1 else 0).sum

def eqv (N : ℕ) (A B : PolyCode) : Bool :=
  (A ++ B).all fun t => decide ((t.2.1 < N ∧ t.2.2.1 < N) →
    cnt A t.2 0 + cnt B t.2 1 = cnt A t.2 1 + cnt B t.2 0)

section Lemmas

variable {R : Type*} [CommRing R] {N : ℕ} {z : R}

theorem val_nil : val N z [] = 0 := rfl

theorem val_cons (t : ℕ × ℕ × ℕ × ℕ) (M : PolyCode) :
    val N z (t :: M) = ((-1) ^ t.1 * z ^ t.2.2.2) • unitMatrix N t.2.1 t.2.2.1 + val N z M := by
  simp [val]

theorem val_append (M M' : PolyCode) : val N z (M ++ M') = val N z M + val N z M' := by
  simp [val]

theorem sval_cons (t : ℕ × ℕ × ℕ × ℕ) (M : PolyCode) :
    sval z (t :: M) = (-1) ^ t.1 * z ^ t.2.2.2 + sval z M := by
  simp [sval]

theorem sval_append (M M' : PolyCode) : sval z (M ++ M') = sval z M + sval z M' := by
  simp [sval]

theorem unitMatrix_of_not {r c : ℕ} (h : ¬ (r < N ∧ c < N)) :
    unitMatrix (R := R) N r c = 0 := by
  unfold unitMatrix
  rw [dite_eq_right h]

theorem unitMatrix_apply (r c : ℕ) (i j : Fin N) :
    unitMatrix (R := R) N r c i j = if r = i ∧ c = j then 1 else 0 := by
  by_cases h : r < N ∧ c < N
  · unfold unitMatrix
    rw [dite_eq_left h, Matrix.single_apply]
    by_cases h1 : r = (i : ℕ) <;> by_cases h2 : c = (j : ℕ)
    · rw [ite_eq_left ⟨Fin.ext h1, Fin.ext h2⟩, ite_eq_left ⟨h1, h2⟩]
    · rw [ite_eq_right fun hh => h2 (congrArg Fin.val hh.2), ite_eq_right fun hh => h2 hh.2]
    · rw [ite_eq_right fun hh => h1 (congrArg Fin.val hh.1), ite_eq_right fun hh => h1 hh.1]
    · rw [ite_eq_right fun hh => h1 (congrArg Fin.val hh.1), ite_eq_right fun hh => h1 hh.1]
  · rw [unitMatrix_of_not h, Matrix.zero_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h ⟨i.isLt, j.isLt⟩

theorem val_apply (M : PolyCode) (i j : Fin N) :
    val N z M i j =
      (M.map fun t => if t.2.1 = (i : ℕ) ∧ t.2.2.1 = (j : ℕ) then (-1) ^ t.1 * z ^ t.2.2.2
        else 0).sum := by
  induction M with
  | nil => simp [val_nil]
  | cons t M ih =>
    rw [val_cons, Matrix.add_apply, ih, List.map_cons, List.sum_cons, Matrix.smul_apply,
      unitMatrix_apply, smul_eq_mul]
    split_ifs <;> simp

theorem unitMatrix_mul (r c r' c' : ℕ) :
    unitMatrix (R := R) N r c * unitMatrix N r' c' =
      if c = r' ∧ c < N then unitMatrix N r c' else 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [unitMatrix_apply]
  split_ifs with hc
  · obtain ⟨rfl, hcN⟩ := hc
    rw [Finset.sum_eq_single ⟨c, hcN⟩]
    · rw [unitMatrix_apply]
      by_cases h1 : r = i <;> by_cases h2 : c' = j <;> simp [h1, h2]
    · intro b _ hb
      have : ¬ (c = (b : ℕ)) := fun h => hb (Fin.ext h.symm)
      simp [this]
    · simp
  · rw [Matrix.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : c = (b : ℕ)
    · have : ¬ (c = r') := fun h => hc ⟨h, h1 ▸ b.isLt⟩
      by_cases h3 : r' = (b : ℕ)
      · exact absurd (h1.trans h3.symm) this
      · simp [h3]
    · simp [h1]

theorem val_flatMap_mul (t : ℕ × ℕ × ℕ × ℕ) (M' : PolyCode) :
    val N z (M'.flatMap fun t' =>
      if t.2.2.1 = t'.2.1 ∧ t.2.2.1 < N then [(t.1 + t'.1, t.2.1, t'.2.2.1, t.2.2.2 + t'.2.2.2)]
      else []) = (((-1) ^ t.1 * z ^ t.2.2.2) • unitMatrix N t.2.1 t.2.2.1) * val N z M' := by
  induction M' with
  | nil => simp [val_nil]
  | cons t' M' ih' =>
    rw [List.flatMap_cons, val_append, ih', val_cons, mul_add]
    congr 1
    rw [smul_mul_smul_comm, unitMatrix_mul]
    split_ifs with hc
    · rw [val_cons, val_nil, add_zero]
      congr 1
      ring
    · rw [val_nil, smul_zero]

theorem val_mul (M M' : PolyCode) : val N z (mul N M M') = val N z M * val N z M' := by
  induction M with
  | nil => simp [mul, val_nil]
  | cons t M ih =>
    rw [mul, List.flatMap_cons, val_append, ← mul, ih, val_cons, add_mul, val_flatMap_mul]

theorem val_transpose (M : PolyCode) : val N z (transpose M) = (val N z M)ᵀ := by
  ext i j
  rw [Matrix.transpose_apply, val_apply, val_apply, transpose, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  by_cases h : t.2.2.1 = (i : ℕ) ∧ t.2.1 = (j : ℕ)
  · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
  · rw [ite_eq_right h, ite_eq_right fun hh => h ⟨hh.2, hh.1⟩]

theorem val_sign (s : ℕ) (M : PolyCode) : val N z (sign s M) = (-1 : R) ^ s • val N z M := by
  induction M with
  | nil => simp [sign, val_nil]
  | cons t M ih =>
    rw [sign, List.map_cons, val_cons, ← sign, ih, val_cons, smul_add, smul_smul, pow_add,
      mul_assoc]

theorem val_rep (k : ℕ) (M : PolyCode) : val N z (rep k M) = (k : R) • val N z M := by
  induction k with
  | zero => simp [rep, val_nil]
  | succ k ih =>
    rw [rep, List.range_succ, List.flatMap_append, val_append, ← rep, ih]
    simp [add_smul]

theorem val_one : val N z (one N) = 1 := by
  ext i j
  rw [val_apply, one, List.map_map, Matrix.one_apply]
  have e : ∀ r ∈ List.range N, ((fun t : ℕ × ℕ × ℕ × ℕ => if t.2.1 = (i : ℕ) ∧ t.2.2.1 = (j : ℕ)
      then (-1 : R) ^ t.1 * z ^ t.2.2.2 else 0) ∘ fun r => (0, r, r, 0)) r =
        if r = (i : ℕ) then (if i = j then 1 else 0) else 0 := fun r _ => by
    simp only [Function.comp_apply, pow_zero, mul_one]
    by_cases h1 : r = (i : ℕ)
    · subst h1
      by_cases h2 : i = j
      · simp [h2]
      · simp [h2, Fin.val_inj]
    · simp [h1]
  rw [List.map_congr_left e, list_sum_map_range]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Fin.val_inj, hb]) (by simp)]
  simp

theorem val_map_shift (s : ℕ × ℕ × ℕ × ℕ) (M : PolyCode) :
    val N z (M.map fun t => (s.1 + t.1, t.2.1, t.2.2.1, s.2.2.2 + t.2.2.2)) =
      ((-1) ^ s.1 * z ^ s.2.2.2) • val N z M := by
  induction M with
  | nil => simp [val_nil]
  | cons t M ih =>
    rw [List.map_cons, val_cons, ih, val_cons, smul_add, smul_smul]
    congr 2
    ring

theorem val_scal (m M : PolyCode) : val N z (scal m M) = sval z m • val N z M := by
  induction m with
  | nil => simp [scal, val_nil, sval]
  | cons s m ih =>
    rw [scal, List.flatMap_cons, val_append, ← scal, ih, sval_cons, add_smul, val_map_shift]

theorem val_place (r c : ℕ) (m : PolyCode) :
    val N z (place r c m) = sval z m • unitMatrix N r c := by
  induction m with
  | nil => simp [place, val_nil, sval]
  | cons t m ih =>
    rw [place, List.map_cons, val_cons, ← place, ih, sval_cons, add_smul]

theorem val_entry (r c : ℕ) (hr : r < N) (hc : c < N) (M : PolyCode) (i j : Fin 1) :
    val 1 z (entry r c M) i j = val N z M ⟨r, hr⟩ ⟨c, hc⟩ := by
  have hi : (i : ℕ) = 0 := by omega
  have hj : (j : ℕ) = 0 := by omega
  induction M with
  | nil => rfl
  | cons t M ih =>
    rw [entry, List.flatMap_cons, ← entry, val_append, Matrix.add_apply, ih, val_cons,
      Matrix.add_apply, Matrix.smul_apply, unitMatrix_apply, smul_eq_mul]
    by_cases h : t.2.1 = r ∧ t.2.2.1 = c
    · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2⟩, val_cons, val_nil, add_zero, Matrix.smul_apply,
        unitMatrix_apply, ite_eq_left ⟨hi.symm, hj.symm⟩, smul_eq_mul]
    · rw [ite_eq_right h, ite_eq_right fun hh => h ⟨hh.1, hh.2⟩, val_nil, Matrix.zero_apply,
        mul_zero]

theorem map_val {S : Type*} [CommRing S] (φ : R →+* S) (M : PolyCode) :
    φ.mapMatrix (val N z M) = val N (φ z) M := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, val_apply, val_apply, map_list_sum,
    List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> simp

theorem map_sval {S : Type*} [CommRing S] (φ : R →+* S) (M : PolyCode) :
    φ (sval z M) = sval (φ z) M := by
  rw [sval, sval, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp

end Lemmas

theorem coeff_term (t : ℕ × ℕ × ℕ × ℕ) (i j e : ℕ) :
    (if t.2.1 = i ∧ t.2.2.1 = j then (-1 : ℤ[X]) ^ t.1 * X ^ t.2.2.2 else 0).coeff e =
      ((if t.2 = (i, j, e) ∧ t.1 % 2 = 0 then 1 else 0 : ℕ) : ℤ) -
        ((if t.2 = (i, j, e) ∧ t.1 % 2 = 1 then 1 else 0 : ℕ) : ℤ) := by
  obtain ⟨s, r, c, e'⟩ := t
  have hC : ((-1 : ℤ[X]) ^ s * X ^ e').coeff e = if e = e' then (-1 : ℤ) ^ s else 0 := by
    rw [show ((-1 : ℤ[X]) ^ s) = C ((-1 : ℤ) ^ s) by simp, coeff_C_mul_X_pow]
  simp only [Prod.mk.injEq]
  by_cases h : r = i ∧ c = j
  · rw [ite_eq_left h, hC]
    obtain ⟨rfl, rfl⟩ := h
    rcases Nat.mod_two_eq_zero_or_one s with hs | hs
    · rw [(Nat.even_iff.mpr hs).neg_one_pow]
      by_cases he : e' = e
      · subst he
        rw [ite_eq_left rfl,
          ite_eq_left (⟨⟨rfl, rfl, rfl⟩, hs⟩ : (r = r ∧ c = c ∧ e' = e') ∧ s % 2 = 0),
          ite_eq_right (fun hh : (r = r ∧ c = c ∧ e' = e') ∧ s % 2 = 1 => by omega)]
        norm_num
      · rw [ite_eq_right (fun hh : e = e' => he hh.symm),
          ite_eq_right (fun hh : (r = r ∧ c = c ∧ e' = e) ∧ s % 2 = 0 => he hh.1.2.2),
          ite_eq_right (fun hh : (r = r ∧ c = c ∧ e' = e) ∧ s % 2 = 1 => he hh.1.2.2)]
        norm_num
    · rw [(Nat.odd_iff.mpr hs).neg_one_pow]
      by_cases he : e' = e
      · subst he
        rw [ite_eq_left rfl,
          ite_eq_right (fun hh : (r = r ∧ c = c ∧ e' = e') ∧ s % 2 = 0 => by omega),
          ite_eq_left (⟨⟨rfl, rfl, rfl⟩, hs⟩ : (r = r ∧ c = c ∧ e' = e') ∧ s % 2 = 1)]
        norm_num
      · rw [ite_eq_right (fun hh : e = e' => he hh.symm),
          ite_eq_right (fun hh : (r = r ∧ c = c ∧ e' = e) ∧ s % 2 = 0 => he hh.1.2.2),
          ite_eq_right (fun hh : (r = r ∧ c = c ∧ e' = e) ∧ s % 2 = 1 => he hh.1.2.2)]
        norm_num
  · rw [ite_eq_right h, coeff_zero]
    split_ifs <;> simp_all

theorem coeff_val {N : ℕ} (M : PolyCode) (i j : Fin N) (e : ℕ) :
    ((val N (X : ℤ[X]) M) i j).coeff e =
      (cnt M ((i : ℕ), (j : ℕ), e) 0 : ℤ) - cnt M ((i : ℕ), (j : ℕ), e) 1 := by
  rw [val_apply]
  induction M with
  | nil => simp [cnt]
  | cons t M ih =>
    rw [List.map_cons, List.sum_cons, coeff_add, ih, coeff_term]
    simp only [cnt, List.map_cons, List.sum_cons, Nat.cast_add]
    ring

theorem cnt_eq_zero {M : PolyCode} {k : ℕ × ℕ × ℕ} (hk : ∀ t ∈ M, t.2 ≠ k) (p : ℕ) :
    cnt M k p = 0 := by
  induction M with
  | nil => rfl
  | cons t M ih =>
    simp only [cnt, List.map_cons, List.sum_cons] at ih ⊢
    rw [ite_eq_right fun hh => hk t List.mem_cons_self hh.1, ih fun t' ht' => hk t'
      (List.mem_cons_of_mem _ ht'), add_zero]

theorem eqv_iff {N : ℕ} (A B : PolyCode) :
    eqv N A B = true ↔ val N (X : ℤ[X]) A = val N X B := by
  constructor
  · intro h
    ext i j e
    rw [coeff_val, coeff_val]
    by_cases hk : ∃ t ∈ A ++ B, t.2 = ((i : ℕ), (j : ℕ), e)
    · obtain ⟨⟨s, r, c, e'⟩, ht, hte⟩ := hk
      have h1 := of_decide_eq_true (List.all_eq_true.mp h _ ht)
      simp only [Prod.mk.injEq] at hte
      obtain ⟨rfl, rfl, rfl⟩ := hte
      have h2 := h1 ⟨i.isLt, j.isLt⟩
      dsimp only at h2
      omega
    · push Not at hk
      rw [cnt_eq_zero (fun t ht => hk t (List.mem_append_left _ ht)),
        cnt_eq_zero (fun t ht => hk t (List.mem_append_left _ ht)),
        cnt_eq_zero (fun t ht => hk t (List.mem_append_right _ ht)),
        cnt_eq_zero (fun t ht => hk t (List.mem_append_right _ ht))]
  · intro h
    refine List.all_eq_true.mpr fun t _ => decide_eq_true fun hin => ?_
    have h1 := congrArg (fun M => (M ⟨t.2.1, hin.1⟩ ⟨t.2.2.1, hin.2⟩).coeff t.2.2.2) h
    simp only [coeff_val] at h1
    have e : (t.2.1, t.2.2.1, t.2.2.2) = t.2 := rfl
    rw [e] at h1
    omega

theorem val_eq_of_eqv {R : Type*} [CommRing R] {N : ℕ} (z : R) {A B : PolyCode}
    (h : eqv N A B = true) : val N z A = val N z B := by
  have h1 := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) z).mapMatrix ((eqv_iff A B).mp h)
  rwa [map_val, map_val, coe_eval₂RingHom, eval₂_X] at h1

theorem exists_sval (q : ℤ[X]) : ∃ m : PolyCode, sval (X : ℤ[X]) m = q := by
  rw [q.as_sum_range_C_mul_X_pow]
  refine Finset.sum_induction _ (fun q => ∃ m : PolyCode, sval (X : ℤ[X]) m = q)
    (fun a b ⟨m, hm⟩ ⟨m', hm'⟩ => ⟨m ++ m', by rw [sval_append, hm, hm']⟩) ⟨[], rfl⟩
    fun e _ => ?_
  refine ⟨List.replicate (q.coeff e).natAbs (if q.coeff e < 0 then 1 else 0, 0, 0, e), ?_⟩
  have h : ∀ k t, sval (X : ℤ[X]) (List.replicate k t) = (k : ℤ[X]) * ((-1) ^ t.1 * X ^ t.2.2.2) :=
    fun k t => by
      induction k with
      | zero => simp [sval]
      | succ k ih =>
        rw [List.replicate_succ, sval_cons, ih]
        push_cast
        ring
  rw [h]
  simp only
  by_cases hneg : q.coeff e < 0
  · rw [ite_eq_left hneg, pow_one]
    have : ((q.coeff e).natAbs : ℤ[X]) = C (-(q.coeff e)) := by
      rw [← map_natCast C, Int.natCast_natAbs, abs_of_neg hneg]
    rw [this, C_neg]
    ring
  · rw [ite_eq_right hneg, pow_zero, one_mul]
    have : ((q.coeff e).natAbs : ℤ[X]) = C (q.coeff e) := by
      rw [← map_natCast C, Int.natCast_natAbs, abs_of_nonneg (not_lt.mp hneg)]
    rw [this]

theorem exists_val {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ[X]) :
    ∃ M : PolyCode, val N (X : ℤ[X]) M = A := by
  rw [Matrix.matrix_eq_sum_single A]
  refine Finset.sum_induction _ (fun A => ∃ M : PolyCode, val N (X : ℤ[X]) M = A)
    (fun a b ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨M ++ M', by rw [val_append, hM, hM']⟩) ⟨[], rfl⟩
    fun i _ => ?_
  refine Finset.sum_induction _ (fun A => ∃ M : PolyCode, val N (X : ℤ[X]) M = A)
    (fun a b ⟨M, hM⟩ ⟨M', hM'⟩ => ⟨M ++ M', by rw [val_append, hM, hM']⟩) ⟨[], rfl⟩
    fun j _ => ?_
  obtain ⟨m, hm⟩ := exists_sval (A i j)
  refine ⟨place i j m, ?_⟩
  rw [val_place, hm]
  unfold unitMatrix
  rw [dite_eq_left ⟨i.isLt, j.isLt⟩, Matrix.smul_single, smul_eq_mul, mul_one]

theorem primrec_mul : Primrec fun x : ℕ × PolyCode × PolyCode => mul x.1 x.2.1 x.2.2 := by
  have hc : PrimrecPred fun z : ((ℕ × PolyCode × PolyCode) × (ℕ × ℕ × ℕ × ℕ)) ×
      (ℕ × ℕ × ℕ × ℕ) => z.1.2.2.2.1 = z.2.2.1 ∧ z.1.2.2.2.1 < z.1.1.1 :=
    Primrec.primrecPred ((Primrec.and.comp
      (primrec_decide_eq (fst.comp (snd.comp (snd.comp (snd.comp fst))))
        (fst.comp (snd.comp snd)))
      (primrec_decide_lt (fst.comp (snd.comp (snd.comp (snd.comp fst))))
        (fst.comp (fst.comp fst)))).of_eq fun _ => by simp [Bool.decide_and])
  exact (list_flatMap (fst.comp snd) (list_flatMap (snd.comp (snd.comp fst))
    (Primrec.ite hc (list_cons.comp (Primrec.pair
      (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp snd))
      (Primrec.pair (fst.comp (snd.comp (snd.comp fst)))
        (Primrec.pair (fst.comp (snd.comp (snd.comp snd)))
          (nat_add.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
            (snd.comp (snd.comp (snd.comp snd)))))))
      (const [])) (const [])).to₂).to₂).of_eq fun _ => rfl

theorem primrec_transpose : Primrec transpose :=
  (list_map Primrec.id (Primrec.pair (fst.comp snd) (Primrec.pair
    (fst.comp (snd.comp (snd.comp snd))) (Primrec.pair (fst.comp (snd.comp snd))
      (snd.comp (snd.comp (snd.comp snd)))))).to₂).of_eq fun _ => rfl

theorem primrec_sign : Primrec₂ sign :=
  (list_map snd (Primrec.pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (snd.comp snd)).to₂).of_eq fun _ => rfl

theorem primrec_rep : Primrec₂ rep :=
  (list_flatMap (list_range.comp fst) (snd.comp fst).to₂).of_eq fun _ => rfl

theorem primrec_one : Primrec one :=
  (list_map list_range (Primrec.pair (const 0) (Primrec.pair snd (Primrec.pair snd
    (const 0)))).to₂).of_eq fun _ => rfl

theorem primrec_scal : Primrec₂ scal :=
  (list_flatMap fst (list_map (snd.comp fst) (Primrec.pair
    (nat_add.comp (fst.comp (snd.comp fst)) (fst.comp snd))
    (Primrec.pair (fst.comp (snd.comp snd)) (Primrec.pair (fst.comp (snd.comp (snd.comp snd)))
      (nat_add.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
        (snd.comp (snd.comp (snd.comp snd))))))).to₂).to₂).of_eq fun _ => rfl

theorem primrec_entry : Primrec fun x : (ℕ × ℕ) × PolyCode => entry x.1.1 x.1.2 x.2 := by
  have hc : PrimrecPred fun y : ((ℕ × ℕ) × PolyCode) × (ℕ × ℕ × ℕ × ℕ) =>
      y.2.2.1 = y.1.1.1 ∧ y.2.2.2.1 = y.1.1.2 :=
    Primrec.primrecPred ((Primrec.and.comp
      (primrec_decide_eq (fst.comp (snd.comp snd)) (fst.comp (fst.comp fst)))
      (primrec_decide_eq (fst.comp (snd.comp (snd.comp snd))) (snd.comp (fst.comp fst)))).of_eq
        fun _ => by simp [Bool.decide_and])
  exact (list_flatMap snd (Primrec.ite hc (list_cons.comp (Primrec.pair (fst.comp snd)
    (Primrec.pair (const 0) (Primrec.pair (const 0) (snd.comp (snd.comp (snd.comp snd))))))
    (const [])) (const [])).to₂).of_eq fun _ => rfl

theorem primrec_cnt : Primrec fun x : PolyCode × (ℕ × ℕ × ℕ) × ℕ => cnt x.1 x.2.1 x.2.2 := by
  have hc : PrimrecPred fun z : (PolyCode × (ℕ × ℕ × ℕ) × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
      z.2.2 = z.1.2.1 ∧ z.2.1 % 2 = z.1.2.2 :=
    Primrec.primrecPred ((Primrec.and.comp
      (primrec_decide_eq (snd.comp snd) (fst.comp (snd.comp fst)))
      (primrec_decide_eq (nat_mod.comp (fst.comp snd) (const 2))
        (snd.comp (snd.comp fst)))).of_eq fun _ => by simp [Bool.decide_and])
  exact (list_sum (list_map fst (Primrec.ite hc (const 1) (const 0)).to₂)).of_eq fun _ => rfl

theorem eqv_eq (N : ℕ) (A B : PolyCode) : eqv N A B = (A ++ B).all fun t =>
    !decide (t.2.1 < N ∧ t.2.2.1 < N) ||
      decide (cnt A t.2 0 + cnt B t.2 1 = cnt A t.2 1 + cnt B t.2 0) := by
  unfold eqv
  congr 1
  funext t
  by_cases hp : t.2.1 < N ∧ t.2.2.1 < N
  · simp [hp]
  · rw [decide_eq_true (fun h => absurd h hp), decide_eq_false hp]
    rfl

theorem primrec_eqv : Primrec fun x : ℕ × PolyCode × PolyCode => eqv x.1 x.2.1 x.2.2 := by
  have hcnt : ∀ (p : ℕ) {f : (ℕ × PolyCode × PolyCode) × (ℕ × ℕ × ℕ × ℕ) → PolyCode},
      Primrec f → Primrec fun y : (ℕ × PolyCode × PolyCode) × (ℕ × ℕ × ℕ × ℕ) =>
        cnt (f y) y.2.2 p :=
    fun p f hf => primrec_cnt.comp (Primrec.pair hf (Primrec.pair (snd.comp snd) (const p)))
  have hA := fst.comp (snd.comp (fst : Primrec fun y : (ℕ × PolyCode × PolyCode) ×
    (ℕ × ℕ × ℕ × ℕ) => y.1))
  have hB := snd.comp (snd.comp (fst : Primrec fun y : (ℕ × PolyCode × PolyCode) ×
    (ℕ × ℕ × ℕ × ℕ) => y.1))
  have hN := fst.comp (fst : Primrec fun y : (ℕ × PolyCode × PolyCode) × (ℕ × ℕ × ℕ × ℕ) => y.1)
  refine (list_all (list_append.comp (fst.comp snd) (snd.comp snd)) (Primrec.or.comp
    (Primrec.not.comp (Primrec.and.comp (primrec_decide_lt (fst.comp (snd.comp snd)) hN)
      (primrec_decide_lt (fst.comp (snd.comp (snd.comp snd))) hN)))
    (primrec_decide_eq (nat_add.comp (hcnt 0 hA) (hcnt 1 hB))
      (nat_add.comp (hcnt 1 hA) (hcnt 0 hB)))).to₂).of_eq fun x => by
      rw [eqv_eq]
      simp only [Bool.decide_and]

end PolyCode

end B0127

module

public import B0091.Integral.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace B0091

open Matrix Module

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem exists_linearIndependent_col {K : Type*} [Field K] {α β : Type*} [Fintype α]
    [Fintype β] (A : Matrix α β K) (r : ℕ) (hr : A.rank = r) :
    ∃ f : Fin r → β, Function.Injective f ∧ LinearIndependent K fun j => A.col (f j) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = r := by
    rw [← hr, rank_eq_finrank_span_cols, ← hspan, finrank_span_eq_card hli]
  let eqv : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨a ∘ eqv, ha.comp eqv.injective, hli.comp eqv eqv.injective⟩

omit [DecidableEq m] [DecidableEq n] in
theorem exists_submatrix_det_ne_zero {K : Type*} [Field K] (A : Matrix m n K) :
    ∃ e : Fin A.rank → m, ∃ f : Fin A.rank → n, Function.Injective e ∧
      Function.Injective f ∧ (A.submatrix e f).det ≠ 0 := by
  obtain ⟨f, hf, hlif⟩ := exists_linearIndependent_col A A.rank rfl
  have hB : (A.submatrix id f)ᵀ.rank = A.rank := by
    rw [rank_transpose, rank_eq_finrank_span_cols]
    have hc : (A.submatrix id f).col = fun j => A.col (f j) := rfl
    rw [hc, finrank_span_eq_card hlif, Fintype.card_fin]
  obtain ⟨e, he, hlie⟩ := exists_linearIndependent_col (A.submatrix id f)ᵀ A.rank hB
  refine ⟨e, f, he, hf, ?_⟩
  have hu : IsUnit (A.submatrix e f) := linearIndependent_row_iff_isUnit.1 hlie
  exact ((isUnit_iff_isUnit_det _).1 hu).ne_zero

omit [DecidableEq m] [DecidableEq n] in
theorem exists_embedding_det_ne_zero (T : Matrix m n ℤ) :
    ∃ e : (Fin (rationalRank T) ↪ m) × (Fin (rationalRank T) ↪ n),
      (T.submatrix e.1 e.2).det ≠ 0 := by
  obtain ⟨e, f, he, hf, hdet⟩ := exists_submatrix_det_ne_zero (T.map (Int.cast : ℤ → ℚ))
  refine ⟨(⟨e, he⟩, ⟨f, hf⟩), fun h => hdet ?_⟩
  have hc := (Int.castRingHom ℚ).map_det (T.submatrix e f)
  rw [show (T.submatrix e f).det = 0 from h, map_zero] at hc
  exact hc.symm

omit [DecidableEq m] [DecidableEq n] in
theorem determinantalDivisor_ne_zero (T : Matrix m n ℤ) :
    determinantalDivisor (rationalRank T) T ≠ 0 := by
  obtain ⟨e, he⟩ := exists_embedding_det_ne_zero T
  intro h
  exact he ((Finset.gcd_eq_zero_iff.1 h) e (Finset.mem_univ e))

omit [DecidableEq m] [DecidableEq n] in
theorem determinantalDivisor_nonneg (r : ℕ) (T : Matrix m n ℤ) :
    0 ≤ determinantalDivisor r T :=
  Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

omit [DecidableEq m] [DecidableEq n] in
theorem determinantalDivisor_dvd (r : ℕ) (T : Matrix m n ℤ) (e : (Fin r ↪ m) × (Fin r ↪ n)) :
    determinantalDivisor r T ∣ (T.submatrix e.1 e.2).det :=
  Finset.gcd_dvd (Finset.mem_univ e)

omit [DecidableEq m] [DecidableEq n] in
theorem one_le_determinantalDivisor (T : Matrix m n ℤ) :
    1 ≤ determinantalDivisor (rationalRank T) T := by
  have h0 := determinantalDivisor_ne_zero T
  have h1 := determinantalDivisor_nonneg (rationalRank T) T
  omega

omit [DecidableEq m] [DecidableEq n] in
theorem exists_minor_not_dvd (T : Matrix m n ℤ) {p : ℕ} (hp : p.Prime) :
    ∃ e : (Fin (rationalRank T) ↪ m) × (Fin (rationalRank T) ↪ n),
      (T.submatrix e.1 e.2).det ≠ 0 ∧
      ¬ (p : ℤ) ^ ((determinantalDivisor (rationalRank T) T).natAbs.factorization p + 1) ∣
        (T.submatrix e.1 e.2).det := by
  set d := determinantalDivisor (rationalRank T) T
  have hd : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (determinantalDivisor_ne_zero T)
  have hnd := Nat.pow_succ_factorization_not_dvd hd hp
  by_contra hcon
  push Not at hcon
  apply hnd
  have : (p : ℤ) ^ (d.natAbs.factorization p + 1) ∣ d := by
    refine Finset.dvd_gcd fun e _ => ?_
    by_cases h : (T.submatrix e.1 e.2).det = 0
    · rw [h]
      exact dvd_zero _
    · exact hcon e h
  have := Int.natAbs_dvd_natAbs.2 this
  simpa [Int.natAbs_pow] using this

end B0091

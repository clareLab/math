module

public import B0079.Biaffine.Interpolation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace B0079

noncomputable section

structure IsFrobeniusSquare (K : Type*) [Field K] [Fintype K] (s : ℕ) : Prop where
  one_le : 1 ≤ s
  card_eq : Fintype.card K = s * s
  cast_eq_zero : (s : K) = 0
  sub_pow : ∀ x y : K, (x - y) ^ s = x ^ s - y ^ s

variable {K : Type*} [Field K] [Fintype K] {s : ℕ}

namespace IsFrobeniusSquare

variable (hK : IsFrobeniusSquare K s)
include hK

theorem pow_pow (x : K) : (x ^ s) ^ s = x := by
  rw [← pow_mul, ← hK.card_eq, FiniteField.pow_card]

theorem neg_one_pow : (-1 : K) ^ s = -1 := by
  have h := hK.sub_pow 0 1
  rwa [zero_sub, zero_pow (by have := hK.one_le; omega), one_pow, zero_sub] at h

theorem pow_injective : Function.Injective fun x : K => x ^ s := by
  intro x y h
  rw [← hK.pow_pow x, ← hK.pow_pow y]
  exact congrArg (· ^ s) h

theorem mul_sub_pow (x y z : K) : (x ^ s * y - z) ^ s = x * y ^ s - z ^ s := by
  rw [hK.sub_pow, mul_pow, hK.pow_pow]

end IsFrobeniusSquare

variable [DecidableEq K]

def delta0 (a : ℕ) : K := if a = 0 then 1 else 0

def pairV (s : ℕ) (γ : K) : Matrix K (Fin s × Fin s) K :=
  fun ζ ab => ζ ^ (s * (ab.1 : ℕ)) * (γ - ζ) ^ (ab.2 : ℕ)

def pairW (s : ℕ) (γ : K) : Matrix (Fin s × Fin s) K K :=
  fun ab ζ => delta0 ab.1 * delta0 ab.2 - ζ ^ (s * (s - 1 - ab.1)) * (γ - ζ) ^ (s - 1 - ab.2)

omit [Fintype K] [DecidableEq K] in
theorem sum_mul_delta0 (hs : 1 ≤ s) (f : ℕ → K) :
    ∑ a : Fin s, f a * delta0 (a : ℕ) = f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => f a * delta0 a) s, Finset.sum_eq_single 0]
  · simp [delta0]
  · intro a _ ha
    simp [delta0, ha]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

omit [Fintype K] [DecidableEq K] in
theorem geom_fin (x y : K) :
    (∑ a : Fin s, x ^ (a : ℕ) * y ^ (s - 1 - a)) * (x - y) = x ^ s - y ^ s := by
  rw [Fin.sum_univ_eq_sum_range (fun a => x ^ a * y ^ (s - 1 - a)) s]
  exact geom_sum₂_mul x y s

theorem pairV_mul_pairW (hK : IsFrobeniusSquare K s) (γ : K) :
    pairV s γ * pairW s γ = 1 := by
  ext ζ ζ'
  rw [Matrix.mul_apply]
  obtain ⟨G1, hG1⟩ : ∃ G1 : K, G1 = ∑ a : Fin s, (ζ ^ s) ^ (a : ℕ) * (ζ' ^ s) ^ (s - 1 - a) :=
    ⟨_, rfl⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : K,
      G2 = ∑ b : Fin s, (γ - ζ) ^ (b : ℕ) * (γ - ζ') ^ (s - 1 - b) := ⟨_, rfl⟩
  have hsplit : ∑ ab, pairV s γ ζ ab * pairW s γ ab ζ' =
      (∑ a : Fin s, ζ ^ (s * (a : ℕ)) * delta0 (a : ℕ)) *
        (∑ b : Fin s, (γ - ζ) ^ (b : ℕ) * delta0 (b : ℕ)) - G1 * G2 := by
    rw [hG1, hG2, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pairV, pairW, ← pow_mul]
    ring
  have e1 := sum_mul_delta0 hK.one_le (fun a : ℕ => ζ ^ (s * a))
  have e2 := sum_mul_delta0 hK.one_le (fun b : ℕ => (γ - ζ) ^ b)
  simp only [mul_zero, pow_zero] at e1 e2
  rw [hsplit, e1, e2, one_mul]
  by_cases h : ζ = ζ'
  · subst h
    have h0 : G1 = 0 := by
      rw [hG1]
      have : ∀ a : Fin s, (ζ ^ s) ^ (a : ℕ) * (ζ ^ s) ^ (s - 1 - a) = (ζ ^ s) ^ (s - 1) := by
        intro a
        rw [← pow_add]
        congr 1
        omega
      simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        hK.cast_eq_zero, zero_mul]
    simp [h0]
  · rw [Matrix.one_apply_ne h]
    have hd : ζ - ζ' ≠ 0 := sub_ne_zero.mpr h
    have h1 : G1 * (ζ - ζ') ^ s = ζ - ζ' := by
      rw [hK.sub_pow, hG1, geom_fin, hK.pow_pow, hK.pow_pow]
    have h2 : G2 * (ζ - ζ') = (ζ - ζ') ^ s := by
      have h := geom_fin (s := s) (γ - ζ) (γ - ζ')
      rw [← hK.sub_pow, ← hG2] at h
      have e3 : γ - ζ - (γ - ζ') = -(ζ - ζ') := by ring
      rw [e3, neg_pow, hK.neg_one_pow, mul_neg, neg_one_mul, neg_inj] at h
      exact h
    have hne : (ζ - ζ') ^ s * (ζ - ζ') ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) hd
    have key : (G1 * G2) * ((ζ - ζ') ^ s * (ζ - ζ')) = 1 * ((ζ - ζ') ^ s * (ζ - ζ')) := by
      calc (G1 * G2) * ((ζ - ζ') ^ s * (ζ - ζ'))
          = (G1 * (ζ - ζ') ^ s) * (G2 * (ζ - ζ')) := by ring
        _ = 1 * ((ζ - ζ') ^ s * (ζ - ζ')) := by rw [h1, h2]; ring
    rw [mul_right_cancel₀ hne key]
    ring

theorem pairW_mul_pairV (hK : IsFrobeniusSquare K s) (γ : K) :
    pairW s γ * pairV s γ = 1 :=
  (Matrix.mul_eq_one_comm_of_card_eq K (Fin s × Fin s) K (by simp [hK.card_eq])).mp
    (pairV_mul_pairW hK γ)

variable {E : Type*} [AddCommGroup E] [Module K E]

def cellValues (s : ℕ) (γ : K) (c : Fin s × Fin s → E) : K → E :=
  fun ζ => ∑ ab, pairV s γ ζ ab • c ab

def cellCoords (s : ℕ) (γ : K) (e : K → E) : Fin s × Fin s → E :=
  fun ab => ∑ ζ, pairW s γ ab ζ • e ζ

theorem cellValues_cellCoords (hK : IsFrobeniusSquare K s) (γ : K) (e : K → E) :
    cellValues s γ (cellCoords s γ e) = e := by
  ext ζ
  simp only [cellValues, cellCoords, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, pairV_mul_pairW hK, Matrix.one_apply, ite_smul,
    one_smul, zero_smul]
  simp

theorem cellCoords_cellValues (hK : IsFrobeniusSquare K s) (γ : K) (c : Fin s × Fin s → E) :
    cellCoords s γ (cellValues s γ c) = c := by
  ext ab
  simp only [cellValues, cellCoords, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, pairW_mul_pairV hK, Matrix.one_apply, ite_smul,
    one_smul, zero_smul]
  simp

theorem cellValues_injective (hK : IsFrobeniusSquare K s) (γ : K) :
    Function.Injective (cellValues (E := E) s γ) := by
  intro c c' h
  rw [← cellCoords_cellValues hK γ c, h, cellCoords_cellValues hK γ c']

omit [Fintype K] [DecidableEq K] in
theorem pairW_mem_polyLE (c : K) (ab : Fin s × Fin s) (ζ : K) :
    (fun y => pairW s (c * y) ab ζ) ∈ polyLE K K (s - 1) := by
  have h := Submodule.sub_mem _ (const_mem_polyLE (K := K) (s - 1)
    ((delta0 ab.1 : K) * delta0 ab.2)) (Submodule.smul_mem _ (ζ ^ (s * (s - 1 - ab.1)))
    (polyLE_mono (by omega) (affine_pow_mem_polyLE c ζ (s - 1 - ab.2))))
  convert h using 1
  ext y
  simp [pairW]

end

end B0079

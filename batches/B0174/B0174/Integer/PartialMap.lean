module

public import B0174.Integer.Unimodular
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace B0174

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pmat (R : Type*) [Zero R] [One R] (f : ι → Option ι) : Matrix ι ι R :=
  Matrix.of fun i j => if f j = some i then 1 else 0

omit [Fintype ι] in
theorem pmat_apply {R : Type*} [Zero R] [One R] (f : ι → Option ι) (i j : ι) :
    pmat R f i j = if f j = some i then 1 else 0 := rfl

theorem pmat_mul {R : Type*} [NonAssocSemiring R] (f g : ι → Option ι) :
    pmat R f * pmat R g = pmat R (fun j => (g j).bind f) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [pmat_apply, mul_ite, mul_one, mul_zero]
  cases hj : g j with
  | none => simp
  | some k =>
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ k) h

omit [Fintype ι] in
theorem pmat_some {R : Type*} [Zero R] [One R] : pmat R (some : ι → Option ι) = 1 := by
  ext i j
  simp only [pmat, of_apply, Option.some.injEq]
  exact if_congr eq_comm rfl rfl

omit [Fintype ι] in
theorem pmat_map {R : Type*} [Ring R] (f : ι → Option ι) :
    (pmat ℤ f).map (Int.castRingHom R) = pmat R f := by
  ext i j
  simp only [pmat, map_apply, of_apply]
  split_ifs <;> simp

def iteratePartial (f : ι → Option ι) : ℕ → ι → Option ι
  | 0 => some
  | k + 1 => fun j => (iteratePartial f k j).bind f

omit [Fintype ι] [DecidableEq ι] in
theorem iteratePartial_zero (f : ι → Option ι) : iteratePartial f 0 = some := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem iteratePartial_succ (f : ι → Option ι) (k : ℕ) (j : ι) :
    iteratePartial f (k + 1) j = (iteratePartial f k j).bind f := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem iteratePartial_one (f : ι → Option ι) : iteratePartial f 1 = f := by
  funext j
  simp [iteratePartial_succ, iteratePartial_zero]

theorem pmat_pow {R : Type*} [Semiring R] (f : ι → Option ι) (k : ℕ) :
    pmat R f ^ k = pmat R (iteratePartial f k) := by
  induction k with
  | zero => rw [pow_zero, iteratePartial_zero, pmat_some]
  | succ k ih =>
    rw [pow_succ', ih, pmat_mul]
    rfl

theorem neg_pow_eq_smul (A : Matrix ι ι ℤ) (k : ℕ) : (-A) ^ k = (-1 : ℤ) ^ k • A ^ k := by
  rw [← neg_one_smul ℤ A, smul_pow]

omit [Fintype ι] [DecidableEq ι] in
theorem iteratePartial_add (f : ι → Option ι) (a b : ℕ) (j : ι) :
    iteratePartial f (a + b) j = (iteratePartial f a j).bind (iteratePartial f b) := by
  induction b with
  | zero => simp [iteratePartial_zero]
  | succ b ih =>
    rw [← add_assoc, iteratePartial_succ, ih, Option.bind_assoc]
    rfl

section Graded

variable (f : ι → Option ι) (deg : ι → ℕ) (hdeg : ∀ j i, f j = some i → deg i = deg j + 1)
include hdeg

omit [Fintype ι] [DecidableEq ι] in
theorem iteratePartial_deg (k : ℕ) (j i : ι) (h : iteratePartial f k j = some i) :
    deg i = deg j + k := by
  induction k generalizing i with
  | zero =>
    rw [iteratePartial_zero, Option.some.injEq] at h
    rw [h, add_zero]
  | succ k ih =>
    rw [iteratePartial_succ] at h
    cases hk : iteratePartial f k j with
    | none => rw [hk] at h; exact absurd h (by simp)
    | some l =>
      rw [hk, Option.bind_some] at h
      rw [hdeg l i h, ih l hk]
      ring

omit [Fintype ι] [DecidableEq ι] in
theorem iteratePartial_eq_unique (k k' : ℕ) (j i : ι) (h : iteratePartial f k j = some i)
    (h' : iteratePartial f k' j = some i) : k = k' := by
  have e1 := iteratePartial_deg f deg hdeg k j i h
  have e2 := iteratePartial_deg f deg hdeg k' j i h'
  omega

omit [Fintype ι] [DecidableEq ι] in
theorem apply_ne_self (j : ι) : f j ≠ some j := by
  intro h
  have := hdeg j j h
  omega

variable (D : ℕ) (hD : ∀ j, deg j ≤ D)
include hD

omit [Fintype ι] [DecidableEq ι] in
theorem iteratePartial_le (k : ℕ) (j i : ι) (h : iteratePartial f k j = some i) : k ≤ D := by
  have e1 := iteratePartial_deg f deg hdeg k j i h
  have := hD i
  omega

theorem pmat_pow_succ_bound {R : Type*} [Semiring R] : pmat R f ^ (D + 1) = 0 := by
  rw [pmat_pow]
  ext i j
  rw [pmat_apply, Matrix.zero_apply, ite_eq_right_iff]
  intro h
  exfalso
  have := iteratePartial_le f deg hdeg D hD (D + 1) j i h
  omega

def signDiag (deg : ι → ℕ) : Matrix ι ι ℤ := diagonal fun i => (-1) ^ deg i

omit hdeg hD in
theorem signDiag_mul_self : signDiag deg * signDiag deg = 1 := by
  rw [signDiag, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [← pow_add, ← two_mul, pow_mul]
  simp

omit hD in
theorem signDiag_conj_pow (k : ℕ) :
    signDiag deg * pmat ℤ (iteratePartial f k) * signDiag deg =
      (-1) ^ k • pmat ℤ (iteratePartial f k) := by
  ext i j
  rw [Matrix.smul_apply, signDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, pmat_apply,
    smul_eq_mul]
  by_cases h : iteratePartial f k j = some i
  · rw [ite_eq_left h, iteratePartial_deg f deg hdeg k j i h, pow_add, mul_one, mul_one]
    calc (-1 : ℤ) ^ deg j * (-1) ^ k * (-1) ^ deg j
        = ((-1) ^ deg j * (-1) ^ deg j) * (-1) ^ k := by ring
      _ = (-1) ^ k := by rw [← pow_add, ← two_mul, pow_mul]; simp
  · rw [ite_eq_right h]
    simp

def pmatInverse (f : ι → Option ι) (D : ℕ) : Matrix ι ι ℤ :=
  ∑ k ∈ Finset.range (D + 1), (-pmat ℤ f) ^ k

theorem one_add_pmat_mul_pmatInverse : (1 + pmat ℤ f) * pmatInverse f D = 1 := by
  have h := mul_neg_geom_sum (-pmat ℤ f) (D + 1)
  rw [sub_neg_eq_add, neg_pow, pmat_pow_succ_bound f deg hdeg D hD, mul_zero, sub_zero] at h
  exact h

theorem inv_one_add_pmat : (1 + pmat ℤ f)⁻¹ = pmatInverse f D :=
  inv_eq_right_inv (one_add_pmat_mul_pmatInverse f deg hdeg D hD)

open Classical in
noncomputable def descendantMat (f : ι → Option ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j => if ∃ k, iteratePartial f k j = some i then 1 else 0

omit [Fintype ι] in
theorem sum_pmat_iteratePartial :
    ∑ k ∈ Finset.range (D + 1), pmat ℤ (iteratePartial f k) = descendantMat f := by
  ext i j
  rw [Matrix.sum_apply]
  simp only [pmat, descendantMat, of_apply]
  split_ifs with h
  · obtain ⟨k₀, hk₀⟩ := h
    have hk₀D := iteratePartial_le f deg hdeg D hD k₀ j i hk₀
    rw [Finset.sum_eq_single k₀]
    · rw [ite_eq_left hk₀]
    · intro k _ hk
      rw [ite_eq_right]
      intro h'
      exact hk (iteratePartial_eq_unique f deg hdeg k k₀ j i h' hk₀)
    · intro hk
      exact absurd (Finset.mem_range.mpr (by omega)) hk
  · push Not at h
    exact Finset.sum_eq_zero fun k _ => ite_eq_right (h k)

theorem signDiag_conj_pmatInverse :
    signDiag deg * pmatInverse f D * signDiag deg = descendantMat f := by
  rw [pmatInverse, Finset.mul_sum, Finset.sum_mul, ← sum_pmat_iteratePartial f deg hdeg D hD]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [neg_pow_eq_smul, pmat_pow, Matrix.mul_smul, Matrix.smul_mul, signDiag_conj_pow f deg hdeg,
    smul_smul, ← pow_add, ← two_mul, pow_mul]
  simp

theorem pmatInverse_eq : pmatInverse f D = signDiag deg * descendantMat f * signDiag deg := by
  rw [← signDiag_conj_pmatInverse f deg hdeg D hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    signDiag_mul_self, Matrix.one_mul, Matrix.mul_assoc, signDiag_mul_self, Matrix.mul_one]

omit hD in
theorem one_sub_pmat_eq : signDiag deg * (1 + pmat ℤ f) * signDiag deg = 1 - pmat ℤ f := by
  have h := signDiag_conj_pow f deg hdeg 1
  rw [iteratePartial_one, pow_one, neg_one_smul] at h
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, signDiag_mul_self, h, sub_eq_add_neg]

omit hdeg hD [Fintype ι] [DecidableEq ι] in
theorem signDiag_abs (i : ι) : |(-1 : ℤ) ^ deg i| = 1 := by simp

omit hD [Fintype ι] in
theorem isTotallyUnimodular_one_sub_pmat : (1 - pmat ℤ f).IsTotallyUnimodular := by
  have hentry : ∀ i j, (1 - pmat ℤ f) i j = (if i = j then 1 else 0) -
      (if f j = some i then 1 else 0) := fun i j => by
    rw [Matrix.sub_apply, Matrix.one_apply, pmat_apply]
  refine isTotallyUnimodular_of_columns _ (fun i j => ?_) (fun j i i' hi hi' => ?_)
    (fun j i i' hi hi' => ?_)
  · rw [hentry]
    by_cases hij : i = j
    · subst hij
      simp [apply_ne_self f deg hdeg i]
    · by_cases hf : f j = some i <;> simp [hij, hf]
  · rw [hentry] at hi hi'
    have h1 : i = j := by
      by_contra hne
      rw [ite_eq_right hne] at hi
      split_ifs at hi <;> omega
    have h2 : i' = j := by
      by_contra hne
      rw [ite_eq_right hne] at hi'
      split_ifs at hi' <;> omega
    rw [h1, h2]
  · rw [hentry] at hi hi'
    have h1 : f j = some i := by
      by_contra hne
      rw [ite_eq_right hne] at hi
      split_ifs at hi <;> omega
    have h2 : f j = some i' := by
      by_contra hne
      rw [ite_eq_right hne] at hi'
      split_ifs at hi' <;> omega
    rw [h1] at h2
    exact Option.some.inj h2

omit hD in
theorem isTotallyUnimodular_one_add_pmat : (1 + pmat ℤ f).IsTotallyUnimodular := by
  have h := IsTotallyUnimodular.diagonal_mul_mul_diagonal
    (isTotallyUnimodular_one_sub_pmat f deg hdeg)
    (fun i => (-1 : ℤ) ^ deg i) (fun i => (-1 : ℤ) ^ deg i) (signDiag_abs deg) (signDiag_abs deg)
  have e : diagonal (fun i => (-1 : ℤ) ^ deg i) * (1 - pmat ℤ f) *
      diagonal (fun i => (-1 : ℤ) ^ deg i) = 1 + pmat ℤ f := by
    rw [← one_sub_pmat_eq f deg hdeg, ← signDiag, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      signDiag_mul_self, Matrix.one_mul, Matrix.mul_assoc, signDiag_mul_self, Matrix.mul_one]
  rwa [e] at h

omit hD hdeg [Fintype ι] [DecidableEq ι] in
theorem isTotallyUnimodular_descendantMat : (descendantMat f).IsTotallyUnimodular := by
  refine isTotallyUnimodular_of_laminar _ (fun i j => ?_) (fun i i' => ?_)
  · simp only [descendantMat, of_apply]
    split_ifs <;> simp
  · have hone : ∀ a b, descendantMat f a b = 1 ↔ ∃ k, iteratePartial f k b = some a := by
      intro a b
      simp only [descendantMat, of_apply]
      split_ifs with h <;> simp [h]
    have hzero : ∀ a b, descendantMat f a b ≠ 1 → descendantMat f a b = 0 := by
      intro a b h
      simp only [descendantMat, of_apply] at h ⊢
      split_ifs with h' <;> simp_all
    by_cases hc : ∃ j, descendantMat f i j = 1 ∧ descendantMat f i' j = 1
    · obtain ⟨j, hj, hj'⟩ := hc
      obtain ⟨k, hk⟩ := (hone i j).mp hj
      obtain ⟨k', hk'⟩ := (hone i' j).mp hj'
      rcases le_total k k' with hkk | hkk
      · left
        have hii' : iteratePartial f (k' - k) i = some i' := by
          rw [← Nat.add_sub_cancel' hkk, iteratePartial_add, hk, Option.bind_some] at hk'
          exact hk'
        intro b hb
        obtain ⟨l, hl⟩ := (hone i b).mp hb
        refine (hone i' b).mpr ⟨l + (k' - k), ?_⟩
        rw [iteratePartial_add, hl, Option.bind_some, hii']
      · right
        left
        have hi'i : iteratePartial f (k - k') i' = some i := by
          rw [← Nat.add_sub_cancel' hkk, iteratePartial_add, hk', Option.bind_some] at hk
          exact hk
        intro b hb
        obtain ⟨l, hl⟩ := (hone i' b).mp hb
        refine (hone i b).mpr ⟨l + (k - k'), ?_⟩
        rw [iteratePartial_add, hl, Option.bind_some, hi'i]
    · right
      right
      intro b hb
      exact hzero i' b fun h => hc ⟨b, hb, h⟩

theorem isTotallyUnimodular_pmatInverse : (pmatInverse f D).IsTotallyUnimodular := by
  rw [pmatInverse_eq f deg hdeg D hD]
  exact IsTotallyUnimodular.diagonal_mul_mul_diagonal
    (isTotallyUnimodular_descendantMat f) _ _
    (signDiag_abs deg) (signDiag_abs deg)

theorem pmatInverse_ne_zero (i j : ι) (h : pmatInverse f D i j ≠ 0) :
    ∃ k, iteratePartial f k j = some i := by
  rw [pmatInverse_eq f deg hdeg D hD] at h
  simp only [signDiag, diagonal_mul, mul_diagonal, descendantMat, of_apply] at h
  by_contra hne
  rw [ite_eq_right hne] at h
  simp at h

omit hdeg hD [Fintype ι] in
theorem one_add_pmat_ne_zero (i j : ι) (h : (1 + pmat ℤ f) i j ≠ 0) :
    i = j ∨ f j = some i := by
  by_contra hne
  push Not at hne
  simp [pmat, hne.1, hne.2] at h

end Graded

theorem card_filter_le_of_injOn {ι Λ : Type*} [Fintype ι] [Fintype Λ] (P : ι → Prop)
    [DecidablePred P] (lab : ι → Λ)
    (hinj : ∀ j j', P j → P j' → lab j = lab j' → j = j') :
    (Finset.univ.filter P).card ≤ Fintype.card Λ := by
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn lab (fun _ _ => Finset.mem_univ _) ?_
  intro j hj j' hj' e
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
  exact hinj j j' hj hj' e

end B0174

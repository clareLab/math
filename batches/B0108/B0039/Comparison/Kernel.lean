module

public import B0039.Hadamard.Barycenter

@[expose] public section

namespace B0039

open Topology Filter Set

noncomputable section

section Defs

variable {U : Type*} [Fintype U]

def IsStoch (P : Matrix U U ℝ) : Prop := (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

def IsStat (π : U → ℝ) (P : Matrix U U ℝ) : Prop := ∀ j, ∑ i, π i * P i j = π j

def kEnergy {X : Type*} [PseudoMetricSpace X] (π : U → ℝ) (P : Matrix U U ℝ) (x : U → X) : ℝ :=
  ∑ i, ∑ j, π i * P i j * dist (x i) (x j) ^ 2

theorem kEnergy_nonneg {X : Type*} [PseudoMetricSpace X] {π : U → ℝ} (hπ : ∀ i, 0 ≤ π i)
    {P : Matrix U U ℝ} (hP : ∀ i j, 0 ≤ P i j) (x : U → X) : 0 ≤ kEnergy π P x :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hπ i) (hP i j)) (sq_nonneg _)

end Defs

section Matrices

variable {U : Type*} [Fintype U] [DecidableEq U]

theorem isStoch_one : IsStoch (1 : Matrix U U ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.one_apply]
    split_ifs <;> norm_num
  · simp [Matrix.one_apply]

omit [DecidableEq U] in
theorem isStoch_mul {P Q : Matrix U U ℝ} (hP : IsStoch P) (hQ : IsStoch Q) :
    IsStoch (P * Q) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hP.1 i k) (hQ.1 k j)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hQ.2, mul_one, hP.2]

theorem isStoch_pow {P : Matrix U U ℝ} (hP : IsStoch P) (k : ℕ) : IsStoch (P ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isStoch_one
  | succ k ih =>
    rw [pow_succ]
    exact isStoch_mul ih hP

theorem isStat_one (π : U → ℝ) : IsStat π (1 : Matrix U U ℝ) := by
  intro j
  simp [Matrix.one_apply]

omit [DecidableEq U] in
theorem isStat_mul {π : U → ℝ} {P Q : Matrix U U ℝ} (hP : IsStat π P) (hQ : IsStat π Q) :
    IsStat π (P * Q) := by
  intro j
  have hP' : ∀ k, ∑ i, π i * P i k = π k := hP
  have hQ' : ∑ k, π k * Q k j = π j := hQ j
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hP', hQ']

theorem isStat_pow {π : U → ℝ} {P : Matrix U U ℝ} (hP : IsStat π P) (k : ℕ) :
    IsStat π (P ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact isStat_one π
  | succ k ih =>
    rw [pow_succ]
    exact isStat_mul ih hP

def lazyK (P : Matrix U U ℝ) : Matrix U U ℝ := fun i j => ((if i = j then 1 else 0) + P i j) / 2

omit [Fintype U] in
theorem lazyK_apply (P : Matrix U U ℝ) (i j : U) :
    lazyK P i j = ((if i = j then 1 else 0) + P i j) / 2 := rfl

theorem isStoch_lazyK {P : Matrix U U ℝ} (hP : IsStoch P) : IsStoch (lazyK P) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [lazyK_apply]
    have := hP.1 i j
    split_ifs <;> positivity
  · simp only [lazyK_apply]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq, hP.2 i]
    simp only [Finset.mem_univ, ite_true]
    norm_num

theorem isStat_lazyK {π : U → ℝ} {P : Matrix U U ℝ} (hP : IsStat π P) : IsStat π (lazyK P) := by
  intro j
  have h1 : ∑ i, π i * (if i = j then (1 : ℝ) else 0) = π j := by simp
  have e : ∀ i, π i * lazyK P i j = (π i * (if i = j then (1 : ℝ) else 0) + π i * P i j) / 2 := by
    intro i
    rw [lazyK_apply]
    ring
  simp only [e]
  rw [← Finset.sum_div, Finset.sum_add_distrib, h1, hP j]
  ring

def cesaro (P : Matrix U U ℝ) (t : ℕ) : Matrix U U ℝ :=
  fun i j => (∑ h ∈ Finset.range t, (lazyK P ^ (h + 1)) i j) / t

theorem cesaro_apply (P : Matrix U U ℝ) (t : ℕ) (i j : U) :
    cesaro P t i j = (∑ h ∈ Finset.range t, (lazyK P ^ (h + 1)) i j) / t := rfl

theorem kEnergy_cesaro {X : Type*} [PseudoMetricSpace X] (π : U → ℝ) (P : Matrix U U ℝ)
    (t : ℕ) (x : U → X) :
    kEnergy π (cesaro P t) x = (∑ h ∈ Finset.range t, kEnergy π (lazyK P ^ (h + 1)) x) / t := by
  have e : ∀ i j, π i * cesaro P t i j * dist (x i) (x j) ^ 2 =
      ∑ h ∈ Finset.range t, π i * (lazyK P ^ (h + 1)) i j * dist (x i) (x j) ^ 2 / t := by
    intro i j
    rw [cesaro_apply, Finset.sum_div, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    ring
  unfold kEnergy
  simp only [e]
  rw [Finset.sum_div]
  simp only [Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.range t) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem isStoch_cesaro {P : Matrix U U ℝ} (hP : IsStoch P) {t : ℕ} (ht : 0 < t) :
    IsStoch (cesaro P t) := by
  have hL := isStoch_pow (isStoch_lazyK hP)
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [cesaro_apply]
    exact div_nonneg (Finset.sum_nonneg fun h _ => (hL (h + 1)).1 i j) (Nat.cast_nonneg _)
  · have hrow : ∀ h : ℕ, ∑ j, (lazyK P ^ (h + 1)) i j = 1 := fun h => (hL (h + 1)).2 i
    simp only [cesaro_apply]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp only [hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact div_self (Nat.cast_ne_zero.2 ht.ne')

theorem cesaro_symm {P : Matrix U U ℝ} (hP : ∀ i j, P i j = P j i) (t : ℕ) (i j : U) :
    cesaro P t i j = cesaro P t j i := by
  have hL : (lazyK P).transpose = lazyK P := by
    ext a b
    rw [Matrix.transpose_apply, lazyK_apply, lazyK_apply, hP b a]
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hpow : ∀ k, (lazyK P ^ k).transpose = lazyK P ^ k := fun k => by
    rw [Matrix.transpose_pow, hL]
  rw [cesaro_apply, cesaro_apply]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Matrix.transpose_apply (lazyK P ^ (h + 1)) j i, hpow]

end Matrices

end

end B0039

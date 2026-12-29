module

public import B0181.Flock.MatrixEquations

@[expose] public section

noncomputable section

open B0178

namespace B0181

open scoped Classical

variable {α K : Type} [DecidableEq α] [Field K]
  {M : Matroid α} {ν : Finset α → ℤ} {σ : K ≃+* K} {c : Finset α → α → α → K}

def exchangeCoefficient (T : Set (Finset α)) (c : Finset α → α → α → K)
    (B : Finset α) (i j : α) : K :=
  if j ∈ B then (if j = i then 1 else 0)
  else if insert j (B.erase i) ∈ T then c B i j else 0

def exchangeDifference (ν : Finset α → ℤ) (B : Finset α) (i j : α) : ℤ :=
  ν (insert j (B.erase i)) - ν B

def SatisfiesExchangeEquations (T : Set (Finset α)) (ν : Finset α → ℤ) (σ : K ≃+* K)
    (c : Finset α → α → α → K) : Prop :=
  ∀ B ∈ T, ∀ C ∈ T, ∀ i ∈ B, ∀ j,
    ∑ k ∈ C, exchangeCoefficient T c B i k *
      (σ ^ exchangeDifference ν B i k) (exchangeCoefficient T c C k j) =
        exchangeCoefficient T c B i j

theorem normalizedMatrix_eq_apply (a : α → ℤ) (B : Finset α) (i j : α) :
    normalizedMatrix M ν σ c a B i j =
      (σ ^ a i) (exchangeCoefficient (initialBases M ν a) c B i j) := by
  unfold normalizedMatrix exchangeCoefficient
  split_ifs <;> simp

theorem exchangeDifference_eq_of_ne_zero {a : α → ℤ} {B : Finset α}
    (hb : B ∈ initialBases M ν a) {i j : α} (hi : i ∈ B)
    (h : exchangeCoefficient (initialBases M ν a) c B i j ≠ 0) :
    exchangeDifference ν B i j = a j - a i := by
  by_cases hj : j ∈ B
  · have he : j = i := by
      by_contra hn
      simp [exchangeCoefficient, hj, hn] at h
    subst j
    simp [exchangeDifference, Finset.insert_erase hi]
  have ht : insert j (B.erase i) ∈ initialBases M ν a := by
    by_contra hn
    simp [exchangeCoefficient, hj, hn] at h
  have he := ((mem_initialBases_iff_of_mem hb).mp ht).2
  rw [sum_insert_erase_of_mem a hi hj] at he
  unfold exchangeDifference
  omega

theorem normalizedMatrix_mul_eq {a : α → ℤ} {B : Finset α}
    (hb : B ∈ initialBases M ν a) {i : α} (hi : i ∈ B) (C : Finset α) (k j : α) :
    normalizedMatrix M ν σ c a B i k * normalizedMatrix M ν σ c a C k j =
      (σ ^ a i) (exchangeCoefficient (initialBases M ν a) c B i k *
        (σ ^ exchangeDifference ν B i k) (exchangeCoefficient (initialBases M ν a) c C k j)) := by
  rw [normalizedMatrix_eq_apply, normalizedMatrix_eq_apply, map_mul]
  by_cases h : exchangeCoefficient (initialBases M ν a) c B i k = 0
  · rw [h, map_zero, zero_mul, zero_mul]
  rw [exchangeDifference_eq_of_ne_zero hb hi h, ← RingAut.mul_apply, ← zpow_add,
    show a i + (a k - a i) = a k by omega]

theorem satisfiesMatrixEquations_iff_exchange :
    SatisfiesMatrixEquations M ν σ c ↔
      ∀ T ∈ Set.range (initialBases M ν), SatisfiesExchangeEquations T ν σ c := by
  constructor
  · rintro h _ ⟨a, rfl⟩ B hb C hc i hi j
    apply (σ ^ a i).injective
    rw [map_sum, ← normalizedMatrix_eq_apply, ← h a B hb C hc i hi j]
    exact Finset.sum_congr rfl fun k _ => (normalizedMatrix_mul_eq hb hi C k j).symm
  · intro h a B hb C hc i hi j
    rw [normalizedMatrix_eq_apply, ← h _ ⟨a, rfl⟩ B hb C hc i hi j, map_sum]
    exact Finset.sum_congr rfl fun k _ => normalizedMatrix_mul_eq hb hi C k j

omit [DecidableEq α] in
theorem finite_initialBases [Finite α] (M : Matroid α) (ν : Finset α → ℤ) :
    (Set.range (initialBases M ν)).Finite := Set.toFinite _

end B0181

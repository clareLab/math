module

public import B0179.Machine.Multiplicity

@[expose] public noncomputable section

namespace B0179.Machine

open B0177

open Matrix

universe u

open scoped Classical

variable (F : Type u) [Field F] {n d : ℕ}

def projection (D : Fin n → Prop) : RM F n n :=
  diagonal fun i => if D i then 1 else 0

def injection (D : Fin n → Prop) (f : Fin n → Fin n) : RM F n n :=
  Matrix.of fun i j => if D j ∧ i = f j then 1 else 0

variable {F}

theorem projection_mul (D : Fin n → Prop) (A : RM F n n) (i j : Fin n) :
    (projection F D * A) i j = if D i then A i j else 0 := by
  simp [projection, diagonal_mul, ite_mul]

theorem mul_projection (A : RM F n n) (D : Fin n → Prop) (i j : Fin n) :
    (A * projection F D) i j = if D j then A i j else 0 := by
  simp [projection, mul_diagonal, mul_ite]

variable (F)

theorem projection_apply (D : Fin n → Prop) (i j : Fin n) :
    projection F D i j = if D i ∧ i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [projection, h]

theorem injection_inverse {D E : Fin n → Prop} {f g : Fin n → Fin n}
    (i j : Fin n) :
    ((injection F D f)ᵀ * injection F E g) i j =
      if D i ∧ E j ∧ f i = g j then 1 else 0 := by
  by_cases hi : D i <;> by_cases hj : E j <;>
    simp [Matrix.mul_apply, injection, hi, hj, Function.swap, eq_comm]

theorem inverse_sum (D : Fin n → Prop) (f : Fin n → Fin d × Fin n)
    (hf : ∀ i j, D i → D j → f i = f j → i = j) :
    let J := fun s => injection F (fun i => D i ∧ (f i).1 = s) (fun i => (f i).2)
    ∑ s, (J s)ᵀ * J s = projection F D := by
  dsimp only
  ext i j
  rw [Matrix.sum_apply, projection_apply]
  simp only [injection_inverse]
  by_cases h : i = j
  · subst j
    by_cases hi : D i <;> simp [hi]
  · rw [show (if D i ∧ i = j then (1 : F) else 0) = 0 by simp [h]]
    apply Finset.sum_eq_zero
    intro s _
    split
    · next H =>
      exact (h (hf _ _ H.1.1 H.2.1.1
        (Prod.ext (H.1.2.trans H.2.1.2.symm) H.2.2))).elim
    · rfl

theorem inverse_product {σ : Type} [DecidableEq σ] (D : σ → Fin n → Prop)
    (f : σ → Fin n → Fin n)
    (hf : ∀ s t i j, D s i → D t j → f s i = f t j → s = t ∧ i = j) (s t : σ) :
    (injection F (D s) (f s))ᵀ * injection F (D t) (f t) =
      if s = t then projection F (D s) else 0 := by
  ext i j
  rw [injection_inverse]
  split
  · next H =>
    obtain ⟨rfl, rfl⟩ := hf s t i j H.1 H.2.1 H.2.2
    simp [projection_apply, H.1]
  · next H =>
    by_cases he : s = t
    · subst t
      by_cases hi : i = j
      · subst j
        simp at H
        simp [projection_apply, H]
      · simp [projection_apply, hi]
    · simp [he]

theorem injection_support {D E G : Fin n → Prop} {f : Fin n → Fin n}
    (h : ∀ i, D i → G i ∧ E (f i)) :
    injection F D f = projection F E * injection F D f * projection F G := by
  ext i j
  rw [mul_projection, projection_mul]
  by_cases h' : D j ∧ i = f j
  · obtain ⟨hg, he⟩ := h j h'.1
    rw [h'.2]
    simp [hg, he]
  · simp [injection, h']

theorem injection_diagonal {D : Fin n → Prop} {f : Fin n → Fin n} {a b : Fin n → F}
    (h : ∀ i, D i → a (f i) = b i) :
    diagonal a * injection F D f = injection F D f * diagonal b := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases h' : D j ∧ i = f j
  · rw [h'.2]
    simp [injection, h'.1, h j h'.1]
  · simp [injection, h']

theorem rank_projection (D : Fin n → Prop) (k : ℕ) (e : Fin k ≃ {i // D i}) :
    (fieldRank F).rank (projection F D) = k := by
  let A : RM F n k := Matrix.of fun i j => if i = (e j).val then 1 else 0
  have ha : Aᵀ * A = 1 := by
    ext i j
    simp [Matrix.mul_apply, A, Function.swap, Matrix.one_apply, Subtype.val_inj, eq_comm]
  have hb : A * Aᵀ = projection F D := by
    ext i j
    rw [Matrix.mul_apply, projection_apply]
    by_cases hi : D i
    · obtain ⟨l, hl⟩ := e.surjective ⟨i, hi⟩
      have he (a : Fin k) : i = (e a).val ↔ l = a := by
        rw [← e.injective.eq_iff, hl, Subtype.ext_iff]
      rw [Finset.sum_eq_single l]
      · simp [A, hl, hi, eq_comm]
      · intro a _ hne
        simp [A, he a, hne.symm]
      · simp
    · have he (a : Fin k) : i ≠ (e a).val := fun h => hi (h.symm ▸ (e a).property)
      simp [A, he, hi]
  have h₁ := (fieldRank F).rank_mul_le_right Aᵀ A
  have h₂ := (fieldRank F).rank_mul_le_left (A * Aᵀ) A
  have h₃ := (fieldRank F).rank_mul_le_left A Aᵀ
  rw [ha, SylvesterRank.rank_one_eq] at h₁
  rw [Matrix.mul_assoc, ha, Matrix.mul_one] at h₂
  rw [← hb]
  linarith [(fieldRank F).rank_le_cols A]

end B0179.Machine

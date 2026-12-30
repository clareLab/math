module

public import B0194.Rank.RegularMatrices
public import B0194.Lemmas

@[expose] public noncomputable section

namespace B0194

open Matrix

universe u

theorem regularMatrices : Statements.RegularMatrices.{u} := by
  intro R _ h m n A
  exact InnerInverse.matrix h A

variable {R : Type*} [Ring R] [StarRing R] {m n : ℕ}

theorem IsMoorePenroseInverse.unique {A : Mat R m n} {B C : Mat R n m}
    (hb : IsMoorePenroseInverse A B) (hc : IsMoorePenroseInverse A C) : B = C := by
  have he : A * B = A * C := by
    have hh : A * B * (A * C) = A * C := by rw [← Matrix.mul_assoc, hb.1]
    have ht := congrArg Matrix.conjTranspose hh
    rw [conjTranspose_mul, hb.2.2.1, hc.2.2.1, ← Matrix.mul_assoc, hc.1] at ht
    exact ht
  have hf : C * A = B * A := by
    have hh : B * A * (C * A) = B * A := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A C, hc.1]
    have ht := congrArg Matrix.conjTranspose hh
    rw [conjTranspose_mul, hb.2.2.2, hc.2.2.2, Matrix.mul_assoc, ← Matrix.mul_assoc A B,
      hb.1] at ht
    exact ht
  calc B = B * A * B := hb.2.1.symm
    _ = C * A * B := by rw [hf]
    _ = C * A * C := by rw [Matrix.mul_assoc, he, Matrix.mul_assoc]
    _ = C := hc.2.1

theorem eq_zero_of_gram_eq_zero
    (hp : ∀ (k : ℕ) (x : Fin k → R), ∑ i, x i * star (x i) = 0 → ∀ i, x i = 0)
    (A : Mat R m n) (ha : Aᴴ * A = 0) : A = 0 := by
  refine Matrix.ext fun i j => ?_
  have hz : ∑ k, star (A k j) * star (star (A k j)) = 0 := by
    simp only [star_star]
    exact congrArg (fun M => M j j) ha
  have hh := hp m (fun k => star (A k j)) hz i
  exact star_eq_zero.mp hh

theorem exists_left_support
    (hr : ∀ a : R, ∃ b : R, a * b * a = a)
    (hp : ∀ (k : ℕ) (x : Fin k → R), ∑ i, x i * star (x i) = 0 → ∀ i, x i = 0)
    (A : Mat R m n) : ∃ X : Mat R n m, A * X * A = A ∧ (A * X)ᴴ = A * X := by
  obtain ⟨B, hb⟩ := InnerInverse.matrix hr (Aᴴ * A)
  let X := B * Aᴴ
  have h1 : Aᴴ * (A - A * X * A) = 0 := by
    unfold X
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Aᴴ,
      ← Matrix.mul_assoc (Aᴴ * A), Matrix.mul_assoc _ Aᴴ A, hb, sub_self]
  have h2 : A * X * A = A := by
    symm
    apply sub_eq_zero.mp
    apply eq_zero_of_gram_eq_zero hp
    rw [conjTranspose_sub, Matrix.sub_mul, h1, conjTranspose_mul, conjTranspose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_zero, Matrix.mul_zero, sub_zero]
  have h3 : A * X * (A * X)ᴴ = (A * X)ᴴ := by
    have he : (A * X)ᴴ = A * Bᴴ * Aᴴ := by
      simp only [X, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
  have h4 := congrArg Matrix.conjTranspose h3
  rw [conjTranspose_mul, conjTranspose_conjTranspose] at h4
  exact ⟨X, h2, h3.symm.trans h4⟩

theorem moorePenroseInverses : Statements.MoorePenroseInverses.{u} := by
  intro R _ _ hr hp m n A
  obtain ⟨X, hx, hx'⟩ := exists_left_support hr hp A
  obtain ⟨Z, hz, hz'⟩ := exists_left_support hr hp Aᴴ
  let Y := Zᴴ
  have hy : A * Y * A = A := by
    have hh := congrArg Matrix.conjTranspose hz
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc] at hh
    exact hh
  have hy' : (Y * A)ᴴ = Y * A := by
    have he : Y * A = Aᴴ * Z := by
      rw [← hz', conjTranspose_mul, conjTranspose_conjTranspose]
    rw [he, hz']
  let B := Y * A * X
  have h1 : A * B = A * X := by
    unfold B
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hy]
  have h2 : B * A = Y * A := by
    unfold B
    rw [Matrix.mul_assoc, Matrix.mul_assoc Y, ← Matrix.mul_assoc A, hx]
  have hb : IsMoorePenroseInverse A B := by
    refine ⟨by rw [h1, hx], ?_, by rw [h1, hx'], by rw [h2, hy']⟩
    rw [h2, Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  exact ⟨B, hb, fun _ hc => hc.unique hb⟩

end B0194

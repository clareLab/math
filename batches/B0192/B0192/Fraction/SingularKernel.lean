module

public import B0192.Fraction.MatrixRank

@[expose] public section

namespace B0192

open Matrix

structure LinearRepresentation (R : Type*) [Ring R] where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  matrix : Matrix ι ι R
  left : ι → R
  right : ι → R

attribute [instance] LinearRepresentation.fintype LinearRepresentation.decEq

section Scalars

variable {D : Type*} [DivisionRing D] {ι κ : Type*} [Fintype κ]

theorem mulVec_mul_right (M : Matrix ι κ D) (v : κ → D) (c : D) :
    M *ᵥ (fun a => v a * c) = fun a => (M *ᵥ v) a * c := by
  funext a
  simp only [mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem dotProduct_mul_right (u v : κ → D) (c : D) :
    u ⬝ᵥ (fun a => v a * c) = (u ⬝ᵥ v) * c := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]

end Scalars

namespace LinearRepresentation

variable {R : Type*} [Ring R] {D : Type*} [DivisionRing D] (f : R →+* D)

noncomputable def value (ρ : LinearRepresentation R) : D :=
  (f ∘ ρ.left) ⬝ᵥ (Ring.inverse (ρ.matrix.map f) *ᵥ (f ∘ ρ.right))

def IsAdmissible (ρ : LinearRepresentation R) : Prop :=
  IsUnit (ρ.matrix.map f)

variable {f}

theorem mulVec_inverse {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) :
    ρ.matrix.map f *ᵥ (Ring.inverse (ρ.matrix.map f) *ᵥ (f ∘ ρ.right)) = f ∘ ρ.right := by
  rw [mulVec_mulVec, Ring.mul_inverse_cancel _ hρ, one_mulVec]

theorem value_eq {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) {z : ρ.ι → D}
    (hz : ρ.matrix.map f *ᵥ z = f ∘ ρ.right) : ρ.value f = (f ∘ ρ.left) ⬝ᵥ z := by
  rw [value, ← hz, mulVec_mulVec, Ring.inverse_mul_cancel _ hρ, one_mulVec]

theorem eq_zero_of_mulVec {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) {v : ρ.ι → D}
    (hv : ρ.matrix.map f *ᵥ v = 0) : v = 0 :=
  isUnit_iff_mulVec_injective.1 hρ v hv

abbrev ofElement (r : R) : LinearRepresentation R where
  ι := Unit
  matrix := 1
  left _ := r
  right _ := 1

theorem isAdmissible_ofElement (r : R) : (ofElement r).IsAdmissible f := by
  simp only [IsAdmissible, ofElement, Matrix.map_one _ (map_zero f) (map_one f)]
  exact isUnit_one

theorem value_ofElement (r : R) : (ofElement r).value f = f r := by
  rw [value_eq (isAdmissible_ofElement r) (z := fun _ => 1)]
  · simp [dotProduct, Finset.univ_unique]
  · funext u
    simp [Matrix.map_one _ (map_zero f) (map_one f)]

abbrev neg (ρ : LinearRepresentation R) : LinearRepresentation R where
  ι := ρ.ι
  matrix := ρ.matrix
  left := -ρ.left
  right := ρ.right

theorem isAdmissible_neg {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) :
    ρ.neg.IsAdmissible f :=
  hρ

theorem value_neg {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) :
    ρ.neg.value f = -ρ.value f := by
  rw [value_eq (isAdmissible_neg hρ) (mulVec_inverse hρ), value]
  have : f ∘ ρ.neg.left = -(f ∘ ρ.left) := by
    funext a
    simp [neg]
  rw [this, neg_dotProduct]

abbrev add (ρ σ : LinearRepresentation R) : LinearRepresentation R where
  ι := ρ.ι ⊕ σ.ι
  matrix := fromBlocks ρ.matrix 0 0 σ.matrix
  left := Sum.elim ρ.left σ.left
  right := Sum.elim ρ.right σ.right

theorem add_matrix_map (ρ σ : LinearRepresentation R) :
    (ρ.add σ).matrix.map f = fromBlocks (ρ.matrix.map f) 0 0 (σ.matrix.map f) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]

theorem isAdmissible_add {ρ σ : LinearRepresentation R} (hρ : ρ.IsAdmissible f)
    (hσ : σ.IsAdmissible f) : (ρ.add σ).IsAdmissible f := by
  rw [IsAdmissible, isUnit_iff_mulVec_injective, add_matrix_map]
  intro v hv
  rw [fromBlocks_mulVec] at hv
  have h1 : ρ.matrix.map f *ᵥ (v ∘ Sum.inl) = 0 := by
    funext a
    simpa using congrFun hv (Sum.inl a)
  have h2 : σ.matrix.map f *ᵥ (v ∘ Sum.inr) = 0 := by
    funext a
    simpa using congrFun hv (Sum.inr a)
  have e1 := eq_zero_of_mulVec hρ h1
  have e2 := eq_zero_of_mulVec hσ h2
  funext x
  cases x with
  | inl a => exact congrFun e1 a
  | inr a => exact congrFun e2 a

theorem value_add {ρ σ : LinearRepresentation R} (hρ : ρ.IsAdmissible f)
    (hσ : σ.IsAdmissible f) : (ρ.add σ).value f = ρ.value f + σ.value f := by
  rw [value_eq (isAdmissible_add hρ hσ) (z := Sum.elim
    (Ring.inverse (ρ.matrix.map f) *ᵥ (f ∘ ρ.right))
    (Ring.inverse (σ.matrix.map f) *ᵥ (f ∘ σ.right)))]
  · have : f ∘ (ρ.add σ).left = Sum.elim (f ∘ ρ.left) (f ∘ σ.left) := by
      funext x
      cases x <;> rfl
    rw [this, sumElim_dotProduct_sumElim]
    rfl
  · rw [add_matrix_map, fromBlocks_mulVec]
    funext x
    cases x with
    | inl a =>
      simpa [add] using congrFun (mulVec_inverse hρ) a
    | inr a =>
      simpa [add] using congrFun (mulVec_inverse hσ) a

abbrev mul (ρ σ : LinearRepresentation R) : LinearRepresentation R where
  ι := ρ.ι ⊕ σ.ι
  matrix := fromBlocks ρ.matrix (Matrix.of fun a b => -(ρ.right a * σ.left b)) 0 σ.matrix
  left := Sum.elim ρ.left 0
  right := Sum.elim 0 σ.right

theorem mul_matrix_map (ρ σ : LinearRepresentation R) :
    (ρ.mul σ).matrix.map f = fromBlocks (ρ.matrix.map f)
      (Matrix.of fun a b => -(f (ρ.right a) * f (σ.left b))) 0 (σ.matrix.map f) := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero f)]
  congr 1
  ext a b
  simp

theorem isAdmissible_mul {ρ σ : LinearRepresentation R} (hρ : ρ.IsAdmissible f)
    (hσ : σ.IsAdmissible f) : (ρ.mul σ).IsAdmissible f := by
  rw [IsAdmissible, isUnit_iff_mulVec_injective, mul_matrix_map]
  intro v hv
  rw [fromBlocks_mulVec] at hv
  have h2 : σ.matrix.map f *ᵥ (v ∘ Sum.inr) = 0 := by
    funext a
    simpa using congrFun hv (Sum.inr a)
  have e2 := eq_zero_of_mulVec hσ h2
  have h1 : ρ.matrix.map f *ᵥ (v ∘ Sum.inl) = 0 := by
    funext a
    have := congrFun hv (Sum.inl a)
    simpa [e2] using this
  have e1 := eq_zero_of_mulVec hρ h1
  funext x
  cases x with
  | inl a => exact congrFun e1 a
  | inr a => exact congrFun e2 a

theorem value_mul {ρ σ : LinearRepresentation R} (hρ : ρ.IsAdmissible f)
    (hσ : σ.IsAdmissible f) : (ρ.mul σ).value f = ρ.value f * σ.value f := by
  set w₁ := Ring.inverse (ρ.matrix.map f) *ᵥ (f ∘ ρ.right)
  set w₂ := Ring.inverse (σ.matrix.map f) *ᵥ (f ∘ σ.right)
  have hx₂ : σ.value f = (f ∘ σ.left) ⬝ᵥ w₂ := rfl
  rw [value_eq (isAdmissible_mul hρ hσ) (z := Sum.elim (fun a => w₁ a * σ.value f) w₂)]
  · have : f ∘ (ρ.mul σ).left = Sum.elim (f ∘ ρ.left) 0 := by
      funext x
      cases x <;> simp [mul]
    rw [this, sumElim_dotProduct_sumElim, zero_dotProduct, add_zero, dotProduct_mul_right]
    rfl
  · rw [mul_matrix_map, fromBlocks_mulVec]
    funext x
    cases x with
    | inl a =>
      have hA : ρ.matrix.map f *ᵥ (fun a => w₁ a * σ.value f) =
          fun a => f (ρ.right a) * σ.value f := by
        rw [mulVec_mul_right, mulVec_inverse hρ]
        rfl
      have hN : (Matrix.of fun a b => -(f (ρ.right a) * f (σ.left b))) *ᵥ w₂ =
          fun a => -(f (ρ.right a) * σ.value f) := by
        funext a
        rw [hx₂]
        simp only [mulVec, dotProduct, of_apply, Function.comp_apply, neg_mul,
          Finset.sum_neg_distrib, mul_assoc, Finset.mul_sum]
      show (ρ.matrix.map f *ᵥ (fun a => w₁ a * σ.value f) +
        (Matrix.of fun a b => -(f (ρ.right a) * f (σ.left b))) *ᵥ w₂) a = f 0
      rw [hA, hN, map_zero]
      simp
    | inr a =>
      show ((0 : Matrix σ.ι ρ.ι D) *ᵥ (fun a => w₁ a * σ.value f) + σ.matrix.map f *ᵥ w₂) a =
        f (σ.right a)
      rw [zero_mulVec, zero_add, mulVec_inverse hσ]
      rfl

abbrev bordered (ρ : LinearRepresentation R) : LinearRepresentation R where
  ι := ρ.ι ⊕ Unit
  matrix := fromBlocks ρ.matrix (Matrix.of fun a _ => ρ.right a)
    (Matrix.of fun _ b => ρ.left b) 0
  left := Sum.elim 0 fun _ => -1
  right := Sum.elim 0 fun _ => 1

theorem bordered_matrix_map (ρ : LinearRepresentation R) :
    ρ.bordered.matrix.map f = fromBlocks (ρ.matrix.map f) (Matrix.of fun a _ => f (ρ.right a))
      (Matrix.of fun _ b => f (ρ.left b)) 0 := by
  rw [fromBlocks_map, Matrix.map_zero _ (map_zero f)]
  congr 1

theorem isAdmissible_bordered_iff {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f) :
    ρ.bordered.IsAdmissible f ↔ ρ.value f ≠ 0 := by
  set w := Ring.inverse (ρ.matrix.map f) *ᵥ (f ∘ ρ.right)
  have hw : ρ.matrix.map f *ᵥ w = f ∘ ρ.right := mulVec_inverse hρ
  rw [IsAdmissible, isUnit_iff_mulVec_injective, bordered_matrix_map]
  constructor
  · intro h hx
    have hv := h (Sum.elim w fun _ => -1) (by
      rw [fromBlocks_mulVec]
      funext x
      cases x with
      | inl a =>
        show (ρ.matrix.map f *ᵥ w + (Matrix.of fun a (_ : Unit) => f (ρ.right a)) *ᵥ
          (fun _ => -1)) a = 0
        rw [hw]
        simp [mulVec, dotProduct, Finset.univ_unique]
      | inr u =>
        show ((Matrix.of fun (_ : Unit) b => f (ρ.left b)) *ᵥ w +
          (0 : Matrix Unit Unit D) *ᵥ (fun _ => -1)) u = 0
        rw [zero_mulVec, add_zero]
        exact hx)
    have := congrFun hv (Sum.inr ())
    simp at this
  · intro hx v hv
    rw [fromBlocks_mulVec] at hv
    set c := v (Sum.inr ())
    have h1 : ρ.matrix.map f *ᵥ (v ∘ Sum.inl + fun a => w a * c) = 0 := by
      rw [mulVec_add, mulVec_mul_right, hw]
      funext a
      have := congrFun hv (Sum.inl a)
      simpa [mulVec, dotProduct, c] using this
    have e1 := eq_zero_of_mulVec hρ h1
    have hl : v ∘ Sum.inl = -fun a => w a * c := eq_neg_of_add_eq_zero_left e1
    have h2 := congrFun hv (Sum.inr ())
    have hc : ρ.value f * c = 0 := by
      have : (f ∘ ρ.left) ⬝ᵥ (v ∘ Sum.inl) = 0 := by
        simpa [mulVec, dotProduct] using h2
      rw [hl, dotProduct_neg, dotProduct_mul_right, neg_eq_zero] at this
      exact this
    have hc0 : c = 0 := (mul_eq_zero.1 hc).resolve_left hx
    funext x
    cases x with
    | inl a =>
      have := congrFun hl a
      simp [hc0] at this
      exact this
    | inr u =>
      cases u
      exact hc0

theorem value_bordered {ρ : LinearRepresentation R} (hρ : ρ.IsAdmissible f)
    (hx : ρ.value f ≠ 0) : ρ.bordered.value f = (ρ.value f)⁻¹ := by
  set w := Ring.inverse (ρ.matrix.map f) *ᵥ (f ∘ ρ.right)
  have hw : ρ.matrix.map f *ᵥ w = f ∘ ρ.right := mulVec_inverse hρ
  rw [value_eq ((isAdmissible_bordered_iff hρ).2 hx)
    (z := Sum.elim (fun a => w a * (ρ.value f)⁻¹) fun _ => -(ρ.value f)⁻¹)]
  · simp [bordered, dotProduct]
  · rw [bordered_matrix_map, fromBlocks_mulVec]
    funext x
    cases x with
    | inl a =>
      show (ρ.matrix.map f *ᵥ (fun a => w a * (ρ.value f)⁻¹) +
        (Matrix.of fun a (_ : Unit) => f (ρ.right a)) *ᵥ (fun _ => -(ρ.value f)⁻¹)) a = f 0
      rw [mulVec_mul_right, hw, map_zero]
      simp [mulVec, dotProduct, Finset.univ_unique]
    | inr u =>
      show ((Matrix.of fun (_ : Unit) b => f (ρ.left b)) *ᵥ (fun a => w a * (ρ.value f)⁻¹) +
        (0 : Matrix Unit Unit D) *ᵥ (fun _ => -(ρ.value f)⁻¹)) u = f 1
      rw [mulVec_mul_right, zero_mulVec, add_zero, map_one]
      exact mul_inv_cancel₀ hx

end LinearRepresentation

end B0192

module

public import B0167.Spectral.RayleighQuotient
public import B0118.Laplacian.Reduction
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace B0167

open Finset Matrix B0118

noncomputable section

variable {n : ℕ}

def pairSum (B : Finset (Fin n)) (g : Fin n → ℝ) : ℝ := ∑ x ∈ B, ∑ y ∈ B, (g x - g y) ^ 2

def blockAverage (B : Finset (Fin n)) (g : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ B then (B.card : ℝ)⁻¹ * ∑ j ∈ B, g j else g i

def hyperedgeWeight (w : Finset (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun x y => ∑ B, if x ∈ B ∧ y ∈ B ∧ x ≠ y then w B / B.card else 0

theorem pairSum_eq (B : Finset (Fin n)) (g : Fin n → ℝ) :
    pairSum B g = 2 * B.card * ∑ x ∈ B, g x ^ 2 - 2 * (∑ x ∈ B, g x) ^ 2 := by
  have h : ∀ x ∈ B, ∑ y ∈ B, (g x - g y) ^ 2 =
      B.card * g x ^ 2 - 2 * g x * ∑ y ∈ B, g y + ∑ y ∈ B, g y ^ 2 := by
    intro x _
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, Finset.mul_sum]
  rw [pairSum, Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem pairSum_nonneg (B : Finset (Fin n)) (g : Fin n → ℝ) : 0 ≤ pairSum B g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pairSum_add_const (B : Finset (Fin n)) (g : Fin n → ℝ) (m : ℝ) :
    pairSum B (fun x => g x + m) = pairSum B g := by
  unfold pairSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem hyperedgeWalk_mulVec (w : Finset (Fin n) → ℝ) (g : Fin n → ℝ) (i : Fin n) :
    (hyperedgeWalk w *ᵥ g) i = ∑ B, w B * (g i - blockAverage B g i) := by
  simp only [hyperedgeWalk, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  congr 1
  unfold blockAverage
  by_cases hi : i ∈ B
  · have h : ∀ j, ((if i = j then (1 : ℝ) else 0) -
        (if i ∈ B ∧ j ∈ B then ((B.card : ℝ))⁻¹ else if i = j then 1 else 0)) * g j =
        (if i = j then g j else 0) - (if j ∈ B then (B.card : ℝ)⁻¹ * g j else 0) := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp only [hi, and_self, ↓reduceIte]
        ring
      · by_cases hj : j ∈ B
        · simp only [hi, hj, hij, and_self, ↓reduceIte]
          ring
        · simp only [hi, hj, hij, and_false, ↓reduceIte]
          ring
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ite_eq_left (mem_univ i),
      ite_eq_left hi]
  · have h : ∀ j, ((if i = j then (1 : ℝ) else 0) -
        (if i ∈ B ∧ j ∈ B then ((B.card : ℝ))⁻¹ else if i = j then 1 else 0)) * g j = 0 := by
      intro j
      simp only [hi, false_and, ↓reduceIte, sub_self, zero_mul]
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_const_zero, ite_eq_right hi, sub_self]

theorem sum_mul_sub_blockAverage (B : Finset (Fin n)) (g : Fin n → ℝ) :
    ∑ i, g i * (g i - blockAverage B g i) = (B.card : ℝ)⁻¹ * pairSum B g / 2 := by
  have h : ∀ i, g i * (g i - blockAverage B g i) =
      if i ∈ B then g i ^ 2 - (B.card : ℝ)⁻¹ * (∑ j ∈ B, g j) * g i else 0 := by
    intro i
    unfold blockAverage
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte]
      ring
    · simp only [hi, ↓reduceIte]
      ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_sub_distrib, ← Finset.mul_sum, pairSum_eq]
  rcases Nat.eq_zero_or_pos B.card with hc | hc
  · rw [Finset.card_eq_zero.1 hc]
    simp
  · have hc' : (B.card : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp

theorem dotProduct_hyperedgeWalk_mulVec (w : Finset (Fin n) → ℝ) (g : Fin n → ℝ) :
    g ⬝ᵥ hyperedgeWalk w *ᵥ g = ∑ B, w B / B.card * pairSum B g / 2 := by
  simp only [dotProduct, hyperedgeWalk_mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  have e : ∑ i, g i * (w B * (g i - blockAverage B g i)) =
      w B * ∑ i, g i * (g i - blockAverage B g i) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, sum_mul_sub_blockAverage]
  ring

theorem dotProduct_hyperedgeWalk_mulVec_nonneg {w : Finset (Fin n) → ℝ} (hw : ∀ B, 0 ≤ w B)
    (g : Fin n → ℝ) : 0 ≤ g ⬝ᵥ hyperedgeWalk w *ᵥ g := by
  rw [dotProduct_hyperedgeWalk_mulVec]
  exact Finset.sum_nonneg fun B _ =>
    div_nonneg (mul_nonneg (div_nonneg (hw B) (Nat.cast_nonneg _)) (pairSum_nonneg B g))
      zero_le_two

theorem isWeight_hyperedgeWeight {w : Finset (Fin n) → ℝ} (hw : ∀ B, 0 ≤ w B) :
    IsWeight (hyperedgeWeight w) := by
  refine ⟨Matrix.IsSymm.ext fun x y => ?_, fun i => ?_, fun i j => ?_⟩
  · simp only [hyperedgeWeight]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases h : y ∈ B ∧ x ∈ B ∧ y ≠ x
    · rw [ite_eq_left h, ite_eq_left ⟨h.2.1, h.1, h.2.2.symm⟩]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨h'.2.1, h'.1, h'.2.2.symm⟩]
  · simp [hyperedgeWeight]
  · exact Finset.sum_nonneg fun B _ => by
      split_ifs
      · exact div_nonneg (hw B) (Nat.cast_nonneg _)
      · exact le_rfl

theorem sum_sum_hyperedgeWeight_mul (w : Finset (Fin n) → ℝ) (d : Fin n → Fin n → ℝ)
    (hd : ∀ x, d x x = 0) :
    ∑ x, ∑ y, hyperedgeWeight w x y * d x y =
      ∑ B, w B / B.card * ∑ x ∈ B, ∑ y ∈ B, d x y := by
  have h : ∀ x y, hyperedgeWeight w x y * d x y =
      ∑ B, if x ∈ B ∧ y ∈ B then w B / B.card * d x y else 0 := by
    intro x y
    simp only [hyperedgeWeight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hxy : x = y
    · subst hxy
      simp [hd]
    · by_cases hb : x ∈ B ∧ y ∈ B
      · rw [ite_eq_left ⟨hb.1, hb.2, hxy⟩, ite_eq_left hb]
      · rw [ite_eq_right fun h' => hb ⟨h'.1, h'.2.1⟩, ite_eq_right hb, zero_mul]
  simp only [h]
  calc ∑ x, ∑ y, ∑ B, (if x ∈ B ∧ y ∈ B then w B / B.card * d x y else 0)
      = ∑ x, ∑ B, ∑ y, (if x ∈ B ∧ y ∈ B then w B / B.card * d x y else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ B, ∑ x, ∑ y, (if x ∈ B ∧ y ∈ B then w B / B.card * d x y else 0) :=
        Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun B _ => ?_
      have hx : ∀ x, ∑ y, (if x ∈ B ∧ y ∈ B then w B / B.card * d x y else 0) =
          if x ∈ B then ∑ y ∈ B, w B / B.card * d x y else 0 := by
        intro x
        by_cases hxB : x ∈ B
        · simp only [hxB, true_and, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
        · simp only [hxB, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp only [hx, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]

theorem dirichletEnergy_hyperedgeWeight (w : Finset (Fin n) → ℝ) (g : Fin n → ℝ) :
    dirichletEnergy (hyperedgeWeight w) g = ∑ B, w B / B.card * pairSum B g / 2 := by
  have h := sum_sum_hyperedgeWeight_mul w (fun x y => (g x - g y) ^ 2) (fun x => by simp)
  rw [dirichletEnergy, h, Finset.sum_div]
  rfl

theorem dirichletEnergy_hyperedgeWeight_eq (w : Finset (Fin n) → ℝ) (g : Fin n → ℝ) :
    dirichletEnergy (hyperedgeWeight w) g = g ⬝ᵥ hyperedgeWalk w *ᵥ g := by
  rw [dirichletEnergy_hyperedgeWeight, dotProduct_hyperedgeWalk_mulVec]

theorem isSymm_hyperedgeWalk (w : Finset (Fin n) → ℝ) : (hyperedgeWalk w).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [hyperedgeWalk, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  congr 1
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : ¬j = i := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte, and_comm]

theorem sum_hyperedgeWalk_row (w : Finset (Fin n) → ℝ) (i : Fin n) :
    ∑ j, hyperedgeWalk w i j = 0 := by
  have h := hyperedgeWalk_mulVec w (fun _ => 1) i
  simp only [mulVec, dotProduct, mul_one] at h
  rw [h]
  refine Finset.sum_eq_zero fun B _ => ?_
  unfold blockAverage
  by_cases hi : i ∈ B
  · have hc : (B.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨i, hi⟩).ne'
    simp only [hi, ↓reduceIte, Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc,
      sub_self, mul_zero]
  · simp only [hi, ↓reduceIte, sub_self, mul_zero]

end

end B0167
